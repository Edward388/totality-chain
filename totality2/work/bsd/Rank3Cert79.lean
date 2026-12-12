/-
  bsd/Rank3Cert79.lean — T39 (goal G900): rank ≥ 3 for 2 congruent curves n ∈ 228001–230000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py, r3s_230000). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert79
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (228486, (false, 2, 1, 323128), (true, 229842, 1, 11951784), (false, 3596451, 5, 8416009593)),
   (229326, (false, 171363, 1, 63086679), (true, 3746250, 1, 7237355400), (true, 489077834281, 266, 341843888904968395))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 2 := rfl

end Rank3Cert79

#print axioms Rank3Cert79.on_curve
#print axioms Rank3Cert79.indep
#print axioms Rank3Cert79.count
