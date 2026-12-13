/-
  hodge/LoCond.lean — HODGE goal HC-T1c-e5 (the lower case is decided at the fixed point g = (a, b)): for a ≠ 0
  and w = b/a with |w₁| + |w₂| ≥ 1 (the upper sign conditions of hodge/UpCase fail), the point u = 1/w satisfies
  b u = a and |u₁| + |u₂| ≥ |u|², the hypotheses of the lower case hodge/LoCaseS.lo_case_s.
    abs_N        |−x| = |x|
    one_mul_g    (1, 0) · b = b
    b_eq         b = a w
    bu_eq        b · (1/w) = a
    nd_inv       |1/w|² = 1/|w|²
    abs1_inv     |1/w|₁ = |w|₁ / |w|²
    sq_zero_of   x² + y² = 0 ⇒ x = 0
    w_ne         |w|₁ ≥ 1 ⇒ |w|² ≠ 0
    lo_cond      the statement
  Lean 4 core plus hodge/UpCase, hodge/LoPoint, hodge/LoDir2. Proofs by hand.
-/
import hodge.UpCase
import hodge.LoPoint
import hodge.LoDir2

namespace LoCond
open Open.HodgeF LibRat Open.RQ P1OctBox AngleW AngScale QAbs LoWedge

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem abs_N (x : Q) : absQ (N x) = absQ x := by
  apply LoPoint.sq_inj _ _ (abs_nn _) (abs_nn _)
  have e1 : M (absQ (N x)) (absQ (N x)) = M (N x) (N x) := abs_sq _
  have e2 : M (absQ x) (absQ x) = M x x := abs_sq _
  rw [e1, e2]
  exact neg_sq x

theorem one_mul_g (b : GQ) : gmul (oneQ, zeroQ) b = b := by
  apply pext
  · show A (M ratR.one b.1) (N (M ratR.zero b.2)) = b.1
    lib_ring
  · show A (M ratR.one b.2) (M ratR.zero b.1) = b.2
    lib_ring

theorem mul_one_g (b : GQ) : gmul b (oneQ, zeroQ) = b :=
  (gm_comm b (oneQ, zeroQ)).trans (one_mul_g b)

/-- **b = a w for w = b/a.** -/
theorem b_eq (a b : GQ) (ha : gnorm2 a ≠ zeroQ) : gmul a (gmul (UpCase.ginv a) b) = b := by
  rw [gm_assoc, gm_comm a (UpCase.ginv a), UpCase.ginv_mul a ha, one_mul_g]

/-- **b · (1/w) = a.** -/
theorem bu_eq (a b : GQ) (ha : gnorm2 a ≠ zeroQ) (hw : gnorm2 (gmul (UpCase.ginv a) b) ≠ zeroQ) :
    gmul b (UpCase.ginv (gmul (UpCase.ginv a) b)) = a := by
  have e := b_eq a b ha
  generalize gmul (UpCase.ginv a) b = w at e hw ⊢
  rw [← e, ← gm_assoc, gm_comm w (UpCase.ginv w), UpCase.ginv_mul w hw, mul_one_g]

theorem g2_nn (w : GQ) : ratPos.nn (gnorm2 w) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)

/-- **|1/w|² = 1/|w|².** -/
theorem nd_inv (w : GQ) (hw : gnorm2 w ≠ zeroQ) : nd (UpCase.ginv w) = invQ (gnorm2 w) := by
  have h : M (gnorm2 w) (invQ (gnorm2 w)) = ratR.one := mul_invQ _ hw
  have e : nd (UpCase.ginv w) = M (invQ (gnorm2 w)) (M (gnorm2 w) (invQ (gnorm2 w))) := by
    show A (M (M (invQ (gnorm2 w)) w.1) (M (invQ (gnorm2 w)) w.1))
        (M (M (invQ (gnorm2 w)) (N w.2)) (M (invQ (gnorm2 w)) (N w.2)))
      = M (invQ (gnorm2 w)) (M (A (M w.1 w.1) (M w.2 w.2)) (invQ (gnorm2 w)))
    generalize invQ (gnorm2 w) = v
    generalize w.1 = x
    generalize w.2 = y
    lib_ring
  rw [e, h]
  show M (invQ (gnorm2 w)) ratR.one = invQ (gnorm2 w)
  lib_ring

/-- **|1/w|₁ = |w|₁ / |w|².** -/
theorem abs1_inv (w : GQ) :
    A (absQ (UpCase.ginv w).1) (absQ (UpCase.ginv w).2) = M (invQ (gnorm2 w)) (A (absQ w.1) (absQ w.2)) := by
  have hs : ratPos.nn (invQ (gnorm2 w)) := LoDir2.nn_inv _ (g2_nn w)
  show A (absQ (M (invQ (gnorm2 w)) w.1)) (absQ (M (invQ (gnorm2 w)) (N w.2)))
    = M (invQ (gnorm2 w)) (A (absQ w.1) (absQ w.2))
  rw [LoPoint.abs_mul _ w.1 hs, LoPoint.abs_mul _ (N w.2) hs, abs_N]
  generalize invQ (gnorm2 w) = v
  generalize absQ w.1 = x
  generalize absQ w.2 = y
  lib_ring

theorem sq_zero_of (x y : Q) (h : A (M x x) (M y y) = ratR.zero) : x = ratR.zero := by
  have hn : ratPos.nn (N (M x x)) := by
    have e : N (M x x) = A (M y y) (N (A (M x x) (M y y))) := by lib_ring
    rw [e, h]
    have e2 : A (M y y) (N ratR.zero) = M y y := by lib_ring
    rw [e2]
    exact ratPos.nn_sq y
  have hx := rat_antisymm _ (ratPos.nn_sq x) hn
  cases rat_noZD _ _ hx with
  | inl h2 => exact h2
  | inr h2 => exact h2

/-- **|w|₁ ≥ 1 forces w ≠ 0.** -/
theorem w_ne (w : GQ) (h : ratPos.nn (A (A (absQ w.1) (absQ w.2)) (N ratR.one))) : gnorm2 w ≠ zeroQ := by
  intro hz
  have hz' : A (M w.1 w.1) (M w.2 w.2) = ratR.zero := hz
  have e2 : A (M w.2 w.2) (M w.1 w.1) = ratR.zero := (ratR.add_comm _ _).trans hz'
  have h1 := sq_zero_of w.1 w.2 hz'
  have h2 := sq_zero_of w.2 w.1 e2
  rw [h1, h2] at h
  have a0 : absQ ratR.zero = ratR.zero := rfl
  rw [a0] at h
  have e : A (A ratR.zero ratR.zero) (N ratR.one) = N ratR.one := by lib_ring
  rw [e] at h
  exact OneLe.one_ne_zero (rat_antisymm _ one_nn h)

/-- **The lower-case hypotheses at u = 1/w.** -/
theorem lo_cond (a b : GQ) (ha : gnorm2 a ≠ zeroQ) (hw : gnorm2 (gmul (UpCase.ginv a) b) ≠ zeroQ)
    (h : ratPos.nn (A (A (absQ (gmul (UpCase.ginv a) b).1) (absQ (gmul (UpCase.ginv a) b).2)) (N ratR.one))) :
    gmul b (UpCase.ginv (gmul (UpCase.ginv a) b)) = a ∧
      ratPos.nn (A (A (absQ (UpCase.ginv (gmul (UpCase.ginv a) b)).1) (absQ (UpCase.ginv (gmul (UpCase.ginv a) b)).2))
        (N (nd (UpCase.ginv (gmul (UpCase.ginv a) b))))) := by
  refine ⟨bu_eq a b ha hw, ?_⟩
  generalize gmul (UpCase.ginv a) b = w at hw h ⊢
  rw [abs1_inv w, nd_inv w hw]
  have hs : ratPos.nn (invQ (gnorm2 w)) := LoDir2.nn_inv _ (g2_nn w)
  have e : A (M (invQ (gnorm2 w)) (A (absQ w.1) (absQ w.2))) (N (invQ (gnorm2 w)))
      = M (invQ (gnorm2 w)) (A (A (absQ w.1) (absQ w.2)) (N ratR.one)) := by
    generalize invQ (gnorm2 w) = v
    generalize absQ w.1 = x
    generalize absQ w.2 = y
    lib_ring
  rw [e]
  exact ratPos.nn_mul _ _ hs h

end LoCond

#print axioms LoCond.abs_N
#print axioms LoCond.one_mul_g
#print axioms LoCond.mul_one_g
#print axioms LoCond.b_eq
#print axioms LoCond.bu_eq
#print axioms LoCond.g2_nn
#print axioms LoCond.nd_inv
#print axioms LoCond.abs1_inv
#print axioms LoCond.sq_zero_of
#print axioms LoCond.w_ne
#print axioms LoCond.lo_cond
