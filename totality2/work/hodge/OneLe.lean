/-
  hodge/OneLe.lean — HODGE goal HC-T1c-e5 (the small step c ≥ 1): over the chain's rationals, c ≥ 0 and c² ≥ 1
  give c ≥ 1. If 1 − c ≥ 0 then (1 − c)(1 + c) is both ≥ 0 and = 1 − c² ≤ 0, hence 0; with no zero divisors either
  1 − c = 0 or 1 + c = 0, and the second contradicts c ≥ 0.
    one_ne_zero   1 ≠ 0
    one_le        the statement
  Lean 4 core plus hodge/LoDir4. Proofs by hand.
-/
import hodge.LoDir4

namespace OneLe
open LibRat Open.RQ LoDir4 LibRing

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem one_ne_zero (h : ratR.one = ratR.zero) : False := by
  have e : (ratR.one).num = (ratR.zero).num := congrArg Q.num h
  have e1 : Int.ofNat 1 = Int.ofNat 0 := e
  exact Int.noConfusion e1 (fun h2 => Nat.noConfusion h2)

/-- **c ≥ 0, c² ≥ 1 ⇒ c ≥ 1.** -/
theorem one_le (c : Q) (hc : ratPos.nn c) (h2 : ratPos.nn (A (M c c) (N ratR.one))) :
    ratPos.nn (A c (N ratR.one)) := by
  cases rat_total (A c (N ratR.one)) with
  | inl h => exact h
  | inr h =>
    have hp : ratPos.nn (M (N (A c (N ratR.one))) (A c ratR.one)) :=
      ratPos.nn_mul _ _ h (ratPos.nn_add _ _ hc LoDir1.one_nn)
    have em : N (M (N (A c (N ratR.one))) (A c ratR.one)) = A (M c c) (N ratR.one) := by lib_ring
    have hn : ratPos.nn (N (M (N (A c (N ratR.one))) (A c ratR.one))) := by
      rw [em]
      exact h2
    have z := rat_antisymm _ hp hn
    cases rat_noZD _ _ z with
    | inl t0 =>
      have e : A c (N ratR.one) = N (N (A c (N ratR.one))) := by lib_ring
      rw [e, t0]
      have e0 : N ratR.zero = ratR.zero := by lib_ring
      rw [e0]
      exact ratPos.nn_zero
    | inr s0 =>
      have e : N c = A ratR.one (N (A c ratR.one)) := by lib_ring
      have hnc : ratPos.nn (N c) := by
        rw [e, s0]
        have e1 : A ratR.one (N ratR.zero) = ratR.one := by lib_ring
        rw [e1]
        exact LoDir1.one_nn
      have c0 : c = ratR.zero := rat_antisymm c hc hnc
      have e2 : ratR.one = A (A c ratR.one) (N c) := by lib_ring
      have e3 : A ratR.zero (N ratR.zero) = ratR.zero := by lib_ring
      exact (one_ne_zero (e2.trans ((congrArg (fun t => A t (N c)) s0).trans
        ((congrArg (fun t => A ratR.zero (N t)) c0).trans e3)))).elim

end OneLe

#print axioms OneLe.one_ne_zero
#print axioms OneLe.one_le
