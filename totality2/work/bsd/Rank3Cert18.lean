/-
  bsd/Rank3Cert18.lean — T39 cycle 668 (goal G380): rank ≥ 3 for three congruent curves n ∈ 58001–60000,
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert18
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (58326, (true, 62658, 1, 5730552), (false, 57600, 1, 2201760), (false, 1554486, 31, 69857318160)),
   (58695, (true, 72111, 1, 11249316), (false, 3225, 1, 3328200), (true, 1221025, 3, 1216428200)),
   (59415, (false, 4335, 1, 3901500), (false, 10404, 1, 5966694), (false, 52215, 1, 6478200))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 3 := rfl

end Rank3Cert18

#print axioms Rank3Cert18.on_curve
#print axioms Rank3Cert18.indep
#print axioms Rank3Cert18.count
