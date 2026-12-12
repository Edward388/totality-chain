/-
  bsd/T39n1.lean — T39 goal T39-n1b: the case n = 1 of the fixed statements T39a and T39b (stmt/T39).
  E_1 : y² = x³ − x has no rational point with y ≠ 0 (bsd/PtReduce reduces a point of PtY 1 to lowest terms,
  bsd/Sel1 excludes those), and Tunnell's counts at n = 1 are A = 2, B = 2, so A ≠ 2B: both directions hold at n = 1.
    no_pty1, tA1, tB1, ne_2b1, t39a_1, t39b_1
  Lean 4 core plus stmt/T39, bsd/PtReduce, bsd/Sel1.
-/
import stmt.T39
import bsd.PtReduce
import bsd.Sel1

namespace T39n1
open Open.BSD

/-- **E_1 has no rational point with y ≠ 0.** -/
theorem no_pty1 : ¬ PtY 1 := fun h =>
  match PtReduce.pt_nt 1 h with
  | ⟨P, hP⟩ => Sel1.no_point_e1 P hP

theorem tA1 : Tunnell.tA 1 = 2 := rfl

theorem tB1 : Tunnell.tB 1 = 2 := rfl

theorem ne_2b1 : Tunnell.tA 1 ≠ 2 * Tunnell.tB 1 := fun h =>
  Nat.noConfusion (Nat.succ.inj (Nat.succ.inj ((tA1.symm.trans h).trans (congrArg (fun x => 2 * x) tB1))))

/-- **T39a at n = 1.** -/
theorem t39a_1 : PtY 1 → Tunnell.tA 1 = 2 * Tunnell.tB 1 := fun h => (no_pty1 h).elim

/-- **T39b at n = 1.** -/
theorem t39b_1 : Tunnell.tA 1 = 2 * Tunnell.tB 1 → PtY 1 := fun h => (ne_2b1 h).elim

end T39n1

#print axioms T39n1.no_pty1
#print axioms T39n1.tA1
#print axioms T39n1.tB1
#print axioms T39n1.ne_2b1
#print axioms T39n1.t39a_1
#print axioms T39n1.t39b_1
