/-
  bsd/T39n2.lean — T39 goal T39-n2: the case n = 2 of the fixed statements T39a and T39b (stmt/T39).
  E_2 : y² = x³ − 4x has no rational point with y ≠ 0 (bsd/PtReduce, bsd/Sel2D), and Tunnell's counts at n = 2 are
  A = #{x² + 4y² + 8z² = 1} = 2, B = #{x² + 4y² + 32z² = 1} = 2, so A ≠ 2B: both directions hold at n = 2.
    no_pty2, tA2, tB2, ne_2b2, t39a_2, t39b_2
  Lean 4 core plus stmt/T39, bsd/PtReduce, bsd/Sel2D.
-/
import stmt.T39
import bsd.PtReduce
import bsd.Sel2D

namespace T39n2
open Open.BSD

/-- **E_2 has no rational point with y ≠ 0.** -/
theorem no_pty2 : ¬ PtY 2 := fun h =>
  match PtReduce.pt_nt 2 h with
  | ⟨P, hP⟩ => Sel2D.no_point_e2 P hP

theorem tA2 : Tunnell.tA 2 = 2 := rfl

theorem tB2 : Tunnell.tB 2 = 2 := rfl

theorem ne_2b2 : Tunnell.tA 2 ≠ 2 * Tunnell.tB 2 := fun h =>
  Nat.noConfusion (Nat.succ.inj (Nat.succ.inj ((tA2.symm.trans h).trans (congrArg (fun x => 2 * x) tB2))))

/-- **T39a at n = 2.** -/
theorem t39a_2 : PtY 2 → Tunnell.tA 2 = 2 * Tunnell.tB 2 := fun h => (no_pty2 h).elim

/-- **T39b at n = 2.** -/
theorem t39b_2 : Tunnell.tA 2 = 2 * Tunnell.tB 2 → PtY 2 := fun h => (ne_2b2 h).elim

end T39n2

#print axioms T39n2.no_pty2
#print axioms T39n2.tA2
#print axioms T39n2.tB2
#print axioms T39n2.ne_2b2
#print axioms T39n2.t39a_2
#print axioms T39n2.t39b_2
