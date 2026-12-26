/-
  lib/acc/AccW66Pair.lean — T46 shared library, P vs NP cell 5' (round 1199, wall W66beta, beta = 1 branch).
  w66pair: let the top be phi(c) = alpha(c mod 3) xor [c odd] (topB). On an additive square of gate counts
  (c11 + c00 = c10 + c01, which holds when no gate contains both inputs of the square), a nonzero second difference of
  phi forces both edge differences to be nonzero mod 3. With the second count bit (second differences all 1), an
  uncovered pair of inputs makes the gate count mod 3 sensitive to both inputs at every point.
    sq_res, par_sq, canc3: the residue and parity bookkeeping on the square.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccXm6Slice
namespace LibAccW66Pair
open LibMod (md md_add md_lt)
open LibAccB2Walsh (par par_add)

theorem h3 : 0 < 3 := Nat.zero_lt_succ 2

theorem no3 (u : Nat) (h : u + 3 < 3) : False :=
  Nat.not_succ_le_zero u (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h)))

/-- Cancellation of residues below 3. -/
theorem canc3 : ∀ u v r : Nat, u < 3 → v < 3 → r < 3 → md 3 (u + r) = md 3 (r + v) → u = v
  | 0, 0, _, _, _, _, _ => rfl
  | 1, 1, _, _, _, _, _ => rfl
  | 2, 2, _, _, _, _, _ => rfl
  | 0, 1, 0, _, _, _, h => absurd h (by decide)
  | 0, 1, 1, _, _, _, h => absurd h (by decide)
  | 0, 1, 2, _, _, _, h => absurd h (by decide)
  | 0, 2, 0, _, _, _, h => absurd h (by decide)
  | 0, 2, 1, _, _, _, h => absurd h (by decide)
  | 0, 2, 2, _, _, _, h => absurd h (by decide)
  | 1, 0, 0, _, _, _, h => absurd h (by decide)
  | 1, 0, 1, _, _, _, h => absurd h (by decide)
  | 1, 0, 2, _, _, _, h => absurd h (by decide)
  | 1, 2, 0, _, _, _, h => absurd h (by decide)
  | 1, 2, 1, _, _, _, h => absurd h (by decide)
  | 1, 2, 2, _, _, _, h => absurd h (by decide)
  | 2, 0, 0, _, _, _, h => absurd h (by decide)
  | 2, 0, 1, _, _, _, h => absurd h (by decide)
  | 2, 0, 2, _, _, _, h => absurd h (by decide)
  | 2, 1, 0, _, _, _, h => absurd h (by decide)
  | 2, 1, 1, _, _, _, h => absurd h (by decide)
  | 2, 1, 2, _, _, _, h => absurd h (by decide)
  | u + 3, _, _, h, _, _, _ => absurd h (no3 u)
  | 0, v + 3, _, _, h, _, _ => absurd h (no3 v)
  | 1, v + 3, _, _, h, _, _ => absurd h (no3 v)
  | 2, v + 3, _, _, h, _, _ => absurd h (no3 v)
  | 0, 1, r + 3, _, _, h, _ => absurd h (no3 r)
  | 0, 2, r + 3, _, _, h, _ => absurd h (no3 r)
  | 1, 0, r + 3, _, _, h, _ => absurd h (no3 r)
  | 1, 2, r + 3, _, _, h, _ => absurd h (no3 r)
  | 2, 0, r + 3, _, _, h, _ => absurd h (no3 r)
  | 2, 1, r + 3, _, _, h, _ => absurd h (no3 r)

/-- If c11 + c00 = c10 + c01 and c10 = c00 (mod 3) then c11 = c01 (mod 3). -/
theorem sq_res (c00 c10 c01 c11 : Nat) (hsq : c11 + c00 = c10 + c01) (h : md 3 c10 = md 3 c00) :
    md 3 c11 = md 3 c01 := by
  have e := congrArg (md 3) hsq
  rw [md_add h3 c11 c00, md_add h3 c10 c01, h] at e
  exact canc3 _ _ _ (md_lt h3 c11) (md_lt h3 c01) (md_lt h3 c00) e

theorem par_sq (c00 c10 c01 c11 : Nat) (hsq : c11 + c00 = c10 + c01) :
    xor (xor (par c00) (par c10)) (xor (par c01) (par c11)) = false := by
  have e := congrArg par hsq
  rw [par_add, par_add] at e
  revert e
  generalize par c00 = a; generalize par c10 = b; generalize par c01 = c; generalize par c11 = d
  cases a <;> cases b <;> cases c <;> cases d <;> intro e <;> first | rfl | exact Bool.noConfusion e

/-- The top phi(c) = alpha(c mod 3) xor [c odd]. -/
def topB (α : Nat → Bool) (c : Nat) : Bool := xor (α (md 3 c)) (par c)

/-- **W66pair.** On an additive square of gate counts (c11 + c00 = c10 + c01, which holds when no gate contains both
    inputs of the square), a beta = 1 top has nonzero second difference only if both edge differences are nonzero
    mod 3. -/
theorem w66pair (α : Nat → Bool) (c00 c10 c01 c11 : Nat) (hsq : c11 + c00 = c10 + c01)
    (h2 : xor (xor (topB α c00) (topB α c10)) (xor (topB α c01) (topB α c11)) = true) :
    md 3 c10 ≠ md 3 c00 ∧ md 3 c01 ≠ md 3 c00 := by
  have hp := par_sq c00 c10 c01 c11 hsq
  unfold topB at h2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := sq_res c00 c10 c01 c11 hsq h
    rw [h, h'] at h2
    revert h2 hp
    generalize α (md 3 c00) = A; generalize α (md 3 c01) = B
    generalize par c00 = a; generalize par c10 = b; generalize par c01 = c; generalize par c11 = d
    cases A <;> cases B <;> cases a <;> cases b <;> cases c <;> cases d <;> intro h2 hp <;>
      first | exact Bool.noConfusion h2 | exact Bool.noConfusion hp
  · have hsq' : c11 + c00 = c01 + c10 := by rw [hsq, Nat.add_comm]
    have h' := sq_res c00 c01 c10 c11 hsq' h
    rw [h, h'] at h2
    revert h2 hp
    generalize α (md 3 c00) = A; generalize α (md 3 c10) = B
    generalize par c00 = a; generalize par c10 = b; generalize par c01 = c; generalize par c11 = d
    cases A <;> cases B <;> cases a <;> cases b <;> cases c <;> cases d <;> intro h2 hp <;>
      first | exact Bool.noConfusion h2 | exact Bool.noConfusion hp

end LibAccW66Pair

#print axioms LibAccW66Pair.w66pair
#print axioms LibAccW66Pair.sq_res
#print axioms LibAccW66Pair.par_sq
#print axioms LibAccW66Pair.canc3
#print axioms LibAccW66Pair.no3
#print axioms LibAccW66Pair.h3
