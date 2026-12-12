/-
  bsd/Rank3Cert54.lean — T39 cycle 2120 (goal G874): rank ≥ 3 for 2 congruent curves n ∈ 176001–178000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert54
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (176470, (false, 176400, 1, 2087400), (true, 2910845, 1, 4957115625), (false, 13037150, 9, 21162874600)),
   (177926, (false, 170471, 2, 285295395), (true, 9801324, 7, 14020500780), (false, 1059247, 4, 2719566297))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 2 := rfl

end Rank3Cert54

#print axioms Rank3Cert54.on_curve
#print axioms Rank3Cert54.indep
#print axioms Rank3Cert54.count
