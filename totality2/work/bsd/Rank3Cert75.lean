/-
  bsd/Rank3Cert75.lean — T39 (goal G896): rank ≥ 3 for 5 congruent curves n ∈ 220001–222000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py, r3s_222000). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert75
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (220110, (true, 889350, 1, 812611800), (true, 832590, 1, 732679200), (false, 35090, 1, 40704400)),
   (220215, (false, 9540, 1, 21488850), (true, 255025, 1, 64953100), (true, 1064291406025, 356, 1097593328253153275)),
   (221190, (false, 2304, 1, 10616544), (false, 31974, 1, 39136176), (true, 253164, 1, 61965612)),
   (221254, (false, 69696, 1, 55437360), (false, 81862, 1, 58811808), (false, 171875, 1, 57762375)),
   (221879, (false, 132496, 1, 64782900), (true, 2849308, 1, 4794996822), (true, 21986068729, 230, 2756599360835067))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 5 := rfl

end Rank3Cert75

#print axioms Rank3Cert75.on_curve
#print axioms Rank3Cert75.indep
#print axioms Rank3Cert75.count
