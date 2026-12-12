/-
  ym/VGoodLC — T45, G69: v-good lists are log-concave.
  Downward induction from the top: VV at k, (x_k + x_{k+2})x_{k+2} ≤ (x_{k+1} + x_{k+3})x_{k+1}, together with
  x_{k+1}x_{k+3} ≤ x_{k+2}² gives x_k x_{k+2} ≤ x_{k+1}² (no division); above the list all entries vanish.
  Lean 4 core only, no axioms.
-/
import ym.TopLC

namespace VGoodLC

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- additive cancellation in an ordered ring -/
theorem cancel_add (a b c : R) (h : O.le (K.add a c) (K.add b c)) : O.le a b := by
  have s := O.add_le_add _ _ _ _ h (O.le_refl (K.neg c))
  rw [show K.add (K.add a c) (K.neg c) = a by lib_ring, show K.add (K.add b c) (K.neg c) = b by lib_ring] at s
  exact s

theorem lc_from_top (X : List R) (hg : L1Full.Good K O X) :
    ∀ (d k : Nat), X.length ≤ k + d →
      O.le (K.mul (co K X k) (co K X (k + 2))) (K.mul (co K X (k + 1)) (co K X (k + 1)))
  | 0, k, h => by
    have z : co K X (k + 2) = K.zero := HeatLR.co_out K X (k + 2) (Nat.le_trans h (Nat.le_add_right k 2))
    rw [z, show K.mul (co K X k) K.zero = K.zero by lib_ring]
    exact O.mul_nonneg _ _ (hg.1 (k + 1)) (hg.1 (k + 1))
  | d + 1, k, h => by
    have ih : O.le (K.mul (co K X (k + 1)) (co K X (k + 3))) (K.mul (co K X (k + 2)) (co K X (k + 2))) :=
      lc_from_top X hg d (k + 1) (Nat.le_trans h (Nat.le_of_eq (by lib_nat)))
    have vv : O.le (K.mul (K.add (co K X k) (co K X (k + 2))) (co K X (k + 2)))
        (K.mul (K.add (co K X (k + 1)) (co K X (k + 3))) (co K X (k + 1))) := hg.2.2.1 k
    -- x_k x_{k+2} + x_{k+2}^2 ≤ x_{k+1}^2 + x_{k+1} x_{k+3} ≤ x_{k+1}^2 + x_{k+2}^2
    have s := O.add_le_add _ _ _ _ vv ih
    apply cancel_add K O _ _ (K.add (K.mul (co K X (k + 2)) (co K X (k + 2))) (K.mul (co K X (k + 1)) (co K X (k + 3))))
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
    · show _ = K.add (K.mul (K.add (co K X k) (co K X (k + 2))) (co K X (k + 2))) (K.mul (co K X (k + 1)) (co K X (k + 3)))
      lib_ring
    · show K.add (K.mul (K.add (co K X (k + 1)) (co K X (k + 3))) (co K X (k + 1))) (K.mul (co K X (k + 2)) (co K X (k + 2))) = _
      lib_ring

/-- **v-good lists are log-concave**: x_k x_{k+2} ≤ x_{k+1}² for every k -/
theorem good_lc (X : List R) (hg : L1Full.Good K O X) (k : Nat) :
    O.le (K.mul (co K X k) (co K X (k + 2))) (K.mul (co K X (k + 1)) (co K X (k + 1))) :=
  lc_from_top K O X hg X.length k (Nat.le_add_left _ _)

end VGoodLC

#print axioms VGoodLC.cancel_add
#print axioms VGoodLC.lc_from_top
#print axioms VGoodLC.good_lc
