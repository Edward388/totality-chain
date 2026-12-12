/-
  ns/YoungM.lean — T37 cycle 776 (goal G487): Young's inequality with a bounded coefficient and no absolute values,
  over any ordered ring without zero divisors (ℚ included):
    M ≥ 0, M ≠ 0, X² ≤ M²  ⇒  2·x·y·X ≤ M·(x² + y²).
  First piece of G484b (the dyadic nonlinearity is one-sided Lipschitz under mode bounds).

  Lean 4 core plus ns/StokesCN (pattern), ns/GoodModesQ, lib/RingTac.
    pos_cancel   M ≥ 0, M ≠ 0, M·Z ≥ 0 ⇒ Z ≥ 0
    young_m      the statement
-/
import ns.StokesCN

namespace YoungM
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge GoodModesQ

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
include O

theorem pos_cancel (M Z : R) (hM : O.nn M) (hM0 : M ≠ K.zero) (h : O.nn (K.mul M Z)) : O.nn Z := by
  cases O.total K.zero Z with
  | inl l => cases l with
    | intro d hd => rw [← hd.2, K.zero_add]; exact hd.1
  | inr l => cases l with
    | intro d hd =>
      have dZ : Z = K.neg d := by
        have : Z = K.add (K.add Z d) (K.neg d) := by lib_ring
        rw [this, hd.2]; lib_ring
      have q0 : O.nn (K.neg (K.mul M d)) := by
        rw [show K.neg (K.mul M d) = K.mul M Z by rw [dZ]; lib_ring]; exact h
      have q1 : O.nn (K.mul M d) := O.nn_mul _ _ hM hd.1
      have z : K.mul M d = K.zero := O.antisym _ _ ⟨_, q0, by lib_ring⟩ ⟨_, q1, K.zero_add _⟩
      have d0 : d = K.zero := by
        cases O.noZD _ _ z with
        | inl e => exact absurd e hM0
        | inr e => exact e
      rw [dZ, d0, show K.neg K.zero = K.zero by lib_ring]; exact O.nn_zero

theorem young_m (M X x y : R) (hM : O.nn M) (hM0 : M ≠ K.zero)
    (hX : Le K O.toCone (K.mul X X) (K.mul M M)) :
    Le K O.toCone (K.mul (K.add K.one K.one) (K.mul (K.mul x y) X)) (K.mul M (K.add (K.mul x x) (K.mul y y))) := by
  cases hX with
  | intro e he =>
    -- M·(M(x²+y²) − 2xyX) = (Mx − Xy)² + (M² − X²) y² = (Mx − Xy)² + e·y²
    let Z := K.add (K.mul M (K.add (K.mul x x) (K.mul y y))) (K.neg (K.mul (K.add K.one K.one) (K.mul (K.mul x y) X)))
    have key : K.mul M Z = K.add (K.mul (K.add (K.mul M x) (K.neg (K.mul X y))) (K.add (K.mul M x) (K.neg (K.mul X y))))
        (K.mul e (K.mul y y)) := by
      have : e = K.add (K.mul M M) (K.neg (K.mul X X)) := by
        have : e = K.add (K.add (K.mul X X) e) (K.neg (K.mul X X)) := by lib_ring
        rw [this, he.2]
      show K.mul M (K.add (K.mul M (K.add (K.mul x x) (K.mul y y))) (K.neg (K.mul (K.add K.one K.one) (K.mul (K.mul x y) X))))
        = _
      rw [this]; lib_ring
    have hZ : O.nn Z := pos_cancel K O M Z hM hM0 (by rw [key]; exact O.nn_add _ _ (O.nn_sq _) (O.nn_mul _ _ he.1 (O.nn_sq _)))
    exact ⟨Z, hZ, by show K.add _ (K.add _ _) = _; lib_ring⟩

end Gen

end YoungM

#print axioms YoungM.pos_cancel
#print axioms YoungM.young_m
