/-
  bsd/Rank3Cert80.lean — T39 (goal G901): rank ≥ 3 for 4 congruent curves n ∈ 230001–232000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py, r3s_232000). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert80
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (230061, (false, 138125, 1, 68377400), (false, 371501, 3, 1241538220), (false, 43194212, 21, 603349462178)),
   (230815, (false, 219961, 1, 32805612), (true, 9567935, 1, 29586999000), (true, 3760265041, 68, 221100162147111)),
   (231166, (false, 42363, 1, 46773459), (true, 19065177, 2, 83147629629), (true, 785849089, 2, 22029692261985)),
   (231710, (true, 441090, 1, 249272400), (false, 141376, 1, 69026832), (true, 3287086, 3, 4606701616))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 4 := rfl

end Rank3Cert80

#print axioms Rank3Cert80.on_curve
#print axioms Rank3Cert80.indep
#print axioms Rank3Cert80.count
