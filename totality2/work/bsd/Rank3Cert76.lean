/-
  bsd/Rank3Cert76.lean — T39 (goal G897): rank ≥ 3 for 1 congruent curve n ∈ 222001–224000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py, r3s_224000). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert76
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (223390, (false, 50410, 1, 48862200), (true, 3962369, 4, 3404501247), (true, 2250268969, 34, 106040775631947))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 1 := rfl

end Rank3Cert76

#print axioms Rank3Cert76.on_curve
#print axioms Rank3Cert76.indep
#print axioms Rank3Cert76.count
