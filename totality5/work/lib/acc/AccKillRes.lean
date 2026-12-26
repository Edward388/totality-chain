/-
  lib/acc/AccKillRes.lean — T46 shared library, P vs NP cell 5' (round 564b). Switch-off residue of a MOD_3 gate table:
  for a non-constant period-3 table t there is exactly one residue w < 3 with ev t w = ev t (w + 2), i.e. the second
  difference coefficient of the gate vanishes after fixing inputs to 1 whose count is w mod 3 (kill_exists, kill_only).
    killR, killR_lt, kill_exists, kill_only
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairSum
namespace LibAccKillRes
set_option autoImplicit false
open LibAccDelta3 (T3 nc)
open LibAccSubXor (ev)

/-- The switch-off residue: the w < 3 with t(w) = t(w+2) (0 for constant tables). -/
def killR (t : T3) : Nat :=
  cond (Bool.beq t.a t.c) 0 (cond (Bool.beq t.b t.a) 1 2)

theorem killR_lt (t : T3) : killR t < 3 := by
  cases t with
  | mk a b c => cases a <;> cases b <;> cases c <;> decide

theorem kill_exists (t : T3) : ev t (killR t) = ev t (killR t + 2) := by
  cases t with
  | mk a b c => cases a <;> cases b <;> cases c <;> rfl

theorem kill_only (t : T3) (h : nc t = true) (w : Nat) (hw : w < 3) (e : ev t w = ev t (w + 2)) : w = killR t := by
  match w, hw with
  | 0, _ => cases t with
    | mk a b c => revert h e; cases a <;> cases b <;> cases c <;> intro h e <;> first | rfl | exact absurd e (by decide) | exact absurd h (by decide)
  | 1, _ => cases t with
    | mk a b c => revert h e; cases a <;> cases b <;> cases c <;> intro h e <;> first | rfl | exact absurd e (by decide) | exact absurd h (by decide)
  | 2, _ => cases t with
    | mk a b c => revert h e; cases a <;> cases b <;> cases c <;> intro h e <;> first | rfl | exact absurd e (by decide) | exact absurd h (by decide)
  | k + 3, hk => exact absurd hk (Nat.not_lt_of_le (Nat.le_add_left 3 k))

end LibAccKillRes

#print axioms LibAccKillRes.killR
#print axioms LibAccKillRes.killR_lt
#print axioms LibAccKillRes.kill_exists
#print axioms LibAccKillRes.kill_only
