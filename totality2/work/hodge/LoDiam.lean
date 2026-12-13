/-
  hodge/LoDiam.lean — HODGE goal HC-T1c-e5 (onto, lower case: the bisected point lies in the diamond): for
  w = r·d with 0 ≤ r ≤ 1/c, c = |d₁| + |d₂|, one has |w₁| + |w₂| = r c ≤ 1, and |w|₁ ≤ 1 gives the four sign
  bounds ±w₁ ± w₂ ≤ 1 required by hodge/OctLoHit.lo_hit.
    abs_ge2     |x| − x ≥ 0 and |x| + x ≥ 0
    diam4       |w₁| + |w₂| ≤ 1 ⇒ the four sign bounds
    rc_le       c·ic = 1, ic − r ≥ 0, c ≥ 0 ⇒ 1 − r c ≥ 0
  Lean 4 core plus hodge/QAbs, hodge/LoDir1. Proofs by hand.
-/
import hodge.QAbs
import hodge.LoDir1

namespace LoDiam
open Open.HodgeF LibRat Open.RQ QAbs LibRing

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- |x| ≥ x and |x| ≥ −x. -/
theorem abs_ge2 (x : Q) : ratPos.nn (A (absQ x) (N x)) ∧ ratPos.nn (A (absQ x) x) := by
  cases x with
  | mk num den dp red =>
    cases num with
    | ofNat n =>
      have hx : ratPos.nn ⟨Int.ofNat n, den, dp, red⟩ := ⟨n, rfl⟩
      have e0 : A ⟨Int.ofNat n, den, dp, red⟩ (N ⟨Int.ofNat n, den, dp, red⟩) = ratR.zero := by lib_ring
      refine ⟨?_, ratPos.nn_add _ _ hx hx⟩
      show ratPos.nn (A ⟨Int.ofNat n, den, dp, red⟩ (N ⟨Int.ofNat n, den, dp, red⟩))
      rw [e0]
      exact ratPos.nn_zero
    | negSucc n =>
      have hn : ratPos.nn (N ⟨Int.negSucc n, den, dp, red⟩) := abs_nn ⟨Int.negSucc n, den, dp, red⟩
      have e0 : A (N ⟨Int.negSucc n, den, dp, red⟩) ⟨Int.negSucc n, den, dp, red⟩ = ratR.zero := by lib_ring
      refine ⟨ratPos.nn_add _ _ hn hn, ?_⟩
      show ratPos.nn (A (N ⟨Int.negSucc n, den, dp, red⟩) ⟨Int.negSucc n, den, dp, red⟩)
      rw [e0]
      exact ratPos.nn_zero

/-- **The diamond: |w₁| + |w₂| ≤ 1 gives the four sign bounds.** -/
theorem diam4 (w : GQ) (h : ratPos.nn (A ratR.one (N (A (absQ w.1) (absQ w.2))))) :
    ratPos.nn (A ratR.one (N (A w.1 w.2))) ∧ ratPos.nn (A ratR.one (N (A (N w.1) w.2))) ∧
      ratPos.nn (A ratR.one (A w.1 w.2)) ∧ ratPos.nn (A ratR.one (N (A w.1 (N w.2)))) := by
  obtain ⟨a1, a2⟩ := abs_ge2 w.1
  obtain ⟨b1, b2⟩ := abs_ge2 w.2
  revert h a1 a2 b1 b2
  generalize absQ w.1 = p
  generalize absQ w.2 = q
  generalize w.1 = x
  generalize w.2 = y
  intro h a1 a2 b1 b2
  have e1 : A ratR.one (N (A x y)) = A (A (A ratR.one (N (A p q))) (A p (N x))) (A q (N y)) := by lib_ring
  have e2 : A ratR.one (N (A (N x) y)) = A (A (A ratR.one (N (A p q))) (A p x)) (A q (N y)) := by lib_ring
  have e3 : A ratR.one (A x y) = A (A (A ratR.one (N (A p q))) (A p x)) (A q y) := by lib_ring
  have e4 : A ratR.one (N (A x (N y))) = A (A (A ratR.one (N (A p q))) (A p (N x))) (A q y) := by lib_ring
  rw [e1, e2, e3, e4]
  exact ⟨ratPos.nn_add _ _ (ratPos.nn_add _ _ h a1) b1, ratPos.nn_add _ _ (ratPos.nn_add _ _ h a2) b1,
    ratPos.nn_add _ _ (ratPos.nn_add _ _ h a2) b2, ratPos.nn_add _ _ (ratPos.nn_add _ _ h a1) b2⟩

/-- **r ≤ 1/c ⇒ r c ≤ 1.** -/
theorem rc_le (r c ic : Q) (hc : ratPos.nn c) (hci : M c ic = ratR.one) (hr : ratPos.nn (A ic (N r))) :
    ratPos.nn (A ratR.one (N (M r c))) := by
  have e : A (M c ic) (N (M r c)) = M c (A ic (N r)) := by lib_ring
  rw [← hci, e]
  exact ratPos.nn_mul _ _ hc hr

end LoDiam

#print axioms LoDiam.abs_ge2
#print axioms LoDiam.diam4
#print axioms LoDiam.rc_le
