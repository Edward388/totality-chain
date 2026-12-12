/-
  bsd/Rank3Cert44.lean — T39 cycle 1706 (goal G847): rank ≥ 3 for 2 congruent curves n ∈ 150001–152000,
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert44
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (150854, (false, 1514051, 5, 4250145207), (false, 11309958, 23, 265666591344), (true, 39542515609, 98, 7857868248795165)),
   (150990, (true, 823690, 1, 734892200), (true, 151725, 1, 5810175), (true, 152460, 1, 8246700))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 2 := rfl

end Rank3Cert44

#print axioms Rank3Cert44.on_curve
#print axioms Rank3Cert44.indep
#print axioms Rank3Cert44.count
