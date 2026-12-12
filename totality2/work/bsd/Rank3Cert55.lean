/-
  bsd/Rank3Cert55.lean — T39 cycle 2140 (goal G875): rank ≥ 3 for 1 congruent curve n ∈ 178001–180000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert55
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (179158, (true, 753750, 1, 635642400), (false, 22743, 2, 108019275), (true, 47214941004, 445, 6769477805274492))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 1 := rfl

end Rank3Cert55

#print axioms Rank3Cert55.on_curve
#print axioms Rank3Cert55.indep
#print axioms Rank3Cert55.count
