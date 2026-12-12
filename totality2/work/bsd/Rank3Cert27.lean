/-
  bsd/Rank3Cert27.lean — T39 cycle 900 (goal G603): rank ≥ 3 for three congruent curves n ∈ 76001–78000 (76245, 76479, 77486),
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert27
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (76245, (false, 195, 1, 1064700), (false, 8619, 1, 7033104), (false, 76176, 1, 895068)),
   (76479, (true, 474721, 1, 322810280), (false, 74529, 1, 4684680), (true, 4381404, 1, 9169671510)),
   (77486, (false, 72283, 1, 7505091), (true, 328457, 2, 62305221), (false, 1006587, 31, 74702064717))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 3 := rfl

end Rank3Cert27

#print axioms Rank3Cert27.on_curve
#print axioms Rank3Cert27.indep
#print axioms Rank3Cert27.count
