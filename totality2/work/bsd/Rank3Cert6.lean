/-
  bsd/Rank3Cert6.lean — T39 cycle 501 (goal G217): rank ≥ 3 for 4 more congruent curves (n = 28806, 29055, 29294, 29614),
  three points whose 2-descent images with E[2] span order 32 (blocks 28601–30000, tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert6
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (28806, (false, 6, 1, 70560), (true, 223494, 1, 104775840), (false, 7738178, 17, 8540100296)),
   (29055, (false, 24336, 1, 2476188), (false, 20631, 1, 2938572), (false, 47775, 2, 23157225)),
   (29294, (true, 169362, 1, 68648064), (true, 1169344, 1, 1264087440), (true, 16409118367489, 20262, 45220576687549079455)),
   (29614, (false, 27508, 1, 1819116), (true, 203814, 1, 91036920), (true, 811801, 4, 593916675))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 4 := rfl

end Rank3Cert6

#print axioms Rank3Cert6.on_curve
#print axioms Rank3Cert6.indep
#print axioms Rank3Cert6.count
