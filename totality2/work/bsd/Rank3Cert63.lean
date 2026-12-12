/-
  bsd/Rank3Cert63.lean — T39 cycle 2330 (goal G884): rank ≥ 3 for 1 congruent curve n ∈ 196001–198000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert63
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (197030, (false, 646, 1, 5007792), (false, 66139, 1, 47731059), (true, 2657644, 3, 3227104628))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 1 := rfl

end Rank3Cert63

#print axioms Rank3Cert63.on_curve
#print axioms Rank3Cert63.indep
#print axioms Rank3Cert63.count
