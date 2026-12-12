/-
  bsd/Rank3Cert56.lean — T39 cycle 2162 (goal G876): rank ≥ 3 for 1 congruent curve n ∈ 180001–182000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert56
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (181589, (false, 387, 1, 3572268), (true, 1047320892, 31, 33419944469046), (false, 1992135347, 279, 624598284563468))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 1 := rfl

end Rank3Cert56

#print axioms Rank3Cert56.on_curve
#print axioms Rank3Cert56.indep
#print axioms Rank3Cert56.count
