/-
  hodge/BisIn.lean — HODGE goal HC-T1c-e4d (onto, lower case): the bisection intervals of hodge/Bisect stay inside
  the starting interval, so the bisected parameter keeps the bounds of the start (sign of the quadrant, the range
  [0, 1/c] of the lower-chart modulus):
    step_lo, step_hi      lo ≤ lo' and hi' ≤ hi after one halving (when lo ≤ hi)
    bis_lo, bis_hi        lo ≤ lo_k and hi_k ≤ hi after k halvings
    bis_in                lo ≤ lo_k ≤ hi_k ≤ hi
  Lean 4 core plus hodge/Bisect. Proofs by hand.
-/
import hodge.Bisect

namespace BisIn
open Open.HodgeF LibRat Open.RQ P1OctBox Bisect

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem self_nn (x : Q) : ratPos.nn (A x (N x)) := by
  have e : A x (N x) = ratR.zero := by lib_ring
  rw [e]
  exact ratPos.nn_zero

theorem half_lo (lo hi : Q) : A (mid lo hi) (N lo) = M c2 (A hi (N lo)) := by
  show A (M c2 (A lo hi)) (N lo) = M c2 (A hi (N lo))
  have e : A (M c2 (A lo hi)) (N lo) = A (M c2 (A hi (N lo))) (M lo (A (M (A ratR.one ratR.one) c2) (N ratR.one))) := by
    lib_ring
  rw [e, two_c2]
  generalize M c2 (A hi (N lo)) = W
  lib_ring

theorem half_hi (lo hi : Q) : A hi (N (mid lo hi)) = M c2 (A hi (N lo)) := by
  show A hi (N (M c2 (A lo hi))) = M c2 (A hi (N lo))
  have e : A hi (N (M c2 (A lo hi))) = A (M c2 (A hi (N lo))) (M hi (A ratR.one (N (M (A ratR.one ratR.one) c2)))) := by
    lib_ring
  rw [e, two_c2]
  generalize M c2 (A hi (N lo)) = W
  lib_ring

/-- **One halving stays inside.** -/
theorem step_in (p : Q → Bool) (iv : Q × Q) (h : ratPos.nn (wid iv)) :
    ratPos.nn (A (step p iv).1 (N iv.1)) ∧ ratPos.nn (A iv.2 (N (step p iv).2)) := by
  have hm : ratPos.nn (M c2 (A iv.2 (N iv.1))) := ratPos.nn_mul _ _ c2_nn h
  unfold step
  cases p (mid iv.1 iv.2) with
  | true =>
    refine ⟨self_nn iv.1, ?_⟩
    show ratPos.nn (A iv.2 (N (mid iv.1 iv.2)))
    rw [half_hi]
    exact hm
  | false =>
    refine ⟨?_, self_nn iv.2⟩
    show ratPos.nn (A (mid iv.1 iv.2) (N iv.1))
    rw [half_lo]
    exact hm

theorem tr_id (a b c : Q) : A (A a (N b)) (A b (N c)) = A a (N c) := by lib_ring

theorem nn_tr (a b c : Q) (h1 : ratPos.nn (A a (N b))) (h2 : ratPos.nn (A b (N c))) : ratPos.nn (A a (N c)) := by
  rw [← tr_id a b c]
  exact ratPos.nn_add _ _ h1 h2

/-- **k halvings stay inside.** -/
theorem bis_in (p : Q → Bool) : ∀ (k : Nat) (iv : Q × Q), ratPos.nn (wid iv) →
    ratPos.nn (A (bis p k iv).1 (N iv.1)) ∧ ratPos.nn (A iv.2 (N (bis p k iv).2))
  | 0, iv, _ => ⟨self_nn iv.1, self_nn iv.2⟩
  | k + 1, iv, h => by
    have s := step_in p iv h
    have r := bis_in p k (step p iv) (step_nn p iv h)
    exact ⟨nn_tr _ _ _ r.1 s.1, nn_tr _ _ _ s.2 r.2⟩

/-- **The bisected interval is ordered.** -/
theorem bis_ord (p : Q → Bool) (k : Nat) (iv : Q × Q) (h : ratPos.nn (wid iv)) :
    ratPos.nn (A (bis p k iv).2 (N (bis p k iv).1)) :=
  bis_nn p k iv h

end BisIn

#print axioms BisIn.self_nn
#print axioms BisIn.half_lo
#print axioms BisIn.half_hi
#print axioms BisIn.step_in
#print axioms BisIn.tr_id
#print axioms BisIn.nn_tr
#print axioms BisIn.bis_in
#print axioms BisIn.bis_ord
