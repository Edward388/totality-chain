/-
  bsd/Rank3Cert8.lean — T39 cycle 530 (goal G244): rank ≥ 3 for 2 more congruent curves (n = 33117, 33286),
  three points whose 2-descent images with E[2] span order 32 (blocks 33001–35000, tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert8
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (33117, (true, 53067, 1, 9552060), (true, 621628, 3, 430101910), (false, 636291, 5, 422538948)),
   (33286, (false, 1602, 1, 1330728), (false, 1683, 1, 1363791), (true, 17937414, 1, 75969453120))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 2 := rfl

end Rank3Cert8

#print axioms Rank3Cert8.on_curve
#print axioms Rank3Cert8.indep
#print axioms Rank3Cert8.count
