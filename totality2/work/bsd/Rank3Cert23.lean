/-
  bsd/Rank3Cert23.lean — T39 cycle 782 (goal G493): rank ≥ 3 for five congruent curves n ∈ 68001–70000,
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert23
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (68295, (true, 76705, 1, 9671500), (false, 5220, 1, 4919850), (false, 7146180, 241, 10603744757550)),
   (68839, (false, 1127, 1, 2310672), (true, 1825648, 1, 2464998228), (false, 347024, 3, 302344660)),
   (69015, (false, 321, 1, 1236492), (true, 70225, 1, 3439700), (false, 20640000, 47, 686241558000)),
   (69509, (false, 15059, 1, 8327220), (true, 177500, 1, 68809650), (false, 4269419, 771, 85375681528060)),
   (69870, (false, 14400, 1, 8204400), (false, 41070, 1, 11455200), (true, 126514, 1, 37514512))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 5 := rfl

end Rank3Cert23

#print axioms Rank3Cert23.on_curve
#print axioms Rank3Cert23.indep
#print axioms Rank3Cert23.count
