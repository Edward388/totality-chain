/-
  bsd/Rank3Cert71.lean — T39 cycle 2490 (goal G892): rank ≥ 3 for 2 congruent curves n ∈ 212001–214000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py, r3s_214000). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert71
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (213231, (true, 1790319, 1, 2378445840), (true, 3207900, 1, 5732838090), (false, 591519, 7, 8022942360)),
   (213455, (false, 213444, 1, 1001154), (false, 72611055, 31, 1634786399400), (true, 341318850625, 718, 188759379384018375))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 2 := rfl

end Rank3Cert71

#print axioms Rank3Cert71.on_curve
#print axioms Rank3Cert71.indep
#print axioms Rank3Cert71.count
