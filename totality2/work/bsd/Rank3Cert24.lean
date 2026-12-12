/-
  bsd/Rank3Cert24.lean — T39 cycle 813 (goal G524): rank ≥ 3 for five congruent curves n ∈ 70001–72000,
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert24
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (70013, (false, 8957, 17, 1914951480), (true, 20999755337401, 4260, 96056106055575821101), (true, 510485478585502225, 1207678, 357361603219319850653481135)),
   (70189, (true, 392533, 1, 241968012), (true, 638428, 3, 73856818), (true, 74132275, 13, 630055609260)),
   (70774, (true, 176418, 1, 67875192), (false, 1768811, 5, 58079637), (true, 2375035212954889, 182742, 11407546731450336429115)),
   (70941, (false, 26741, 1, 10745020), (true, 284089, 2, 7240805), (true, 10553413, 1, 34283060812)),
   (70959, (false, 327, 1, 1283148), (true, 97216, 1, 20719160), (true, 153328, 1, 53222428))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 5 := rfl

end Rank3Cert24

#print axioms Rank3Cert24.on_curve
#print axioms Rank3Cert24.indep
#print axioms Rank3Cert24.count
