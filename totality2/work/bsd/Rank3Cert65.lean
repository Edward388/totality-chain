/-
  bsd/Rank3Cert65.lean — T39 cycle 2350 (goal G885): rank ≥ 3 for 4 congruent curves n ∈ 198001–200000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert65
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (198061, (true, 99879613, 3, 998035756172), (true, 8563096369, 198, 334092628705535), (true, 48168397729, 144, 10533165631440625)),
   (199310, (false, 193819, 1, 20454621), (true, 36709900, 9, 199757581100), (false, 3141304979, 183, 330079014054881)),
   (199374, (false, 30926, 1, 34637120), (true, 485002, 1, 307906984), (false, 14062823, 34, 862685830819)),
   (199805, (false, 1796, 1, 8467242), (true, 214245, 1, 35790300), (true, 711595405, 9, 18977427893600))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 4 := rfl

end Rank3Cert65

#print axioms Rank3Cert65.on_curve
#print axioms Rank3Cert65.indep
#print axioms Rank3Cert65.count
