/-
  lib/acc/AccKillOne.lean — T46 shared library, P vs NP cell 5' (round 1096). Switch-off residues of a MOD_3 gate
  (kil of AccLiveSum): a non-constant period-3 gate function has exactly one residue c < 3 with t(c) = t(c+2)
  (kill_one), a constant one has three (kill_const). So choosing targets that switch off all large gates is an exact
  F_3 linear consistency condition.
    nKill, kill_one, kill_const
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLiveSum
import lib.acc.AccDelta3
namespace LibAccKillOne
set_option autoImplicit false
open LibAccDelta3 (T3 nc)
open LibAccLiveSum (kil)

/-- the number of switch-off residues c < 3 of a gate (kil t c = false). -/
def nKill (t : T3) : Nat := cond (kil t 0) 0 1 + cond (kil t 1) 0 1 + cond (kil t 2) 0 1

/-- **A non-constant MOD_3 gate has exactly one switch-off residue** (a constant one has three). -/
theorem kill_one (t : T3) (h : nc t = true) : nKill t = 1 := by
  cases t with
  | mk a b c => cases a <;> cases b <;> cases c <;> first | rfl | exact Bool.noConfusion h

theorem kill_const (t : T3) (h : nc t = false) : nKill t = 3 := by
  cases t with
  | mk a b c => cases a <;> cases b <;> cases c <;> first | rfl | exact Bool.noConfusion h

end LibAccKillOne

#print axioms LibAccKillOne.kill_one
#print axioms LibAccKillOne.kill_const
