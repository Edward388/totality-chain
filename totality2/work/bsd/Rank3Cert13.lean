/-
  bsd/Rank3Cert13.lean — T39 cycle 586 (goal G300): rank ≥ 3 for the congruent curve n = 43870,
  three points whose 2-descent images with E[2] span order 32 (blocks 43001–45000, tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert13
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (43870, (false, 1926, 1, 1923432), (true, 485809, 2, 315747273), (false, 386420, 3, 50387500))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 1 := rfl

end Rank3Cert13

#print axioms Rank3Cert13.on_curve
#print axioms Rank3Cert13.indep
#print axioms Rank3Cert13.count
