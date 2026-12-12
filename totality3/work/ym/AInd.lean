/-
  ym/AInd — T45, G54 (induction route for (A)): the tail of a v-good list is v-good.
  If X = x₀ :: X' is v-good then so is X' (co X' j = co X (j+1); the v-monotonicity conditions shift by one and the
  base condition of X' follows from the first v-condition of X). With T_n(x) ≥ T_{n−1}(Sx) this would give (A) for
  every n by induction from LC0. Lean 4 core only, no axioms.
-/
import ym.A2

namespace AInd

open YMChain QBinom HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem co_cons (x0 : R) (X : List R) (j : Nat) : co K (x0 :: X) (j + 1) = co K X j := rfl

/-- **the tail of a v-good list is v-good** -/
theorem good_tail (x0 : R) (X : List R) (hg : L1Full.Good K O (x0 :: X)) : L1Full.Good K O X := by
  have ⟨hb, hpos, hv, h0⟩ := hg
  refine ⟨fun j => hb (j + 1), fun j hj => hpos (j + 1) (Nat.succ_lt_succ hj), fun m => hv (m + 1), ?_⟩
  -- base: X₁² ≤ (X₀ + X₂) X₀ from VV at 0 of x0 :: X:  (x₀ + X₁) X₁ ≤ (X₀ + X₂) X₀
  have v0 := hv 0
  unfold HalfRatio.VV at v0
  have e1 : co K (x0 :: X) 0 = x0 := rfl
  show O.le (K.mul (co K X 1) (co K X 1)) (K.mul (K.add (co K X 0) (co K X 2)) (co K X 0))
  have e : K.mul (K.add (co K (x0 :: X) 0) (co K (x0 :: X) (0 + 2))) (co K (x0 :: X) (0 + 2))
      = K.add (K.mul x0 (co K X 1)) (K.mul (co K X 1) (co K X 1)) := by
    show K.mul (K.add x0 (co K X 1)) (co K X 1) = _; lib_ring
  have e' : K.mul (K.add (co K (x0 :: X) (0 + 1)) (co K (x0 :: X) (0 + 3))) (co K (x0 :: X) (0 + 1))
      = K.mul (K.add (co K X 0) (co K X 2)) (co K X 0) := rfl
  rw [e, e'] at v0
  have p : O.le K.zero (K.mul x0 (co K X 1)) := O.mul_nonneg _ _ (hb 0) (hb 2)
  have := O.add_le_add _ _ _ _ p (O.le_refl (K.mul (co K X 1) (co K X 1)))
  rw [show K.add K.zero (K.mul (co K X 1) (co K X 1)) = K.mul (co K X 1) (co K X 1) by lib_ring] at this
  exact O.le_trans _ _ _ this v0

end AInd

#print axioms AInd.co_cons
#print axioms AInd.good_tail
