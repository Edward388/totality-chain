/-
  bsd/Rank3Cert38.lean — T39 cycle 1564 (goal G840): rank ≥ 3 for 3 congruent curves n ∈ 136001–138000,
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert38
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (136445, (false, 84100, 1, 31159050), (false, 9604, 13, 2259801894), (true, 7078201719121, 994, 18828061885435207119)),
   (136830, (false, 74420, 1, 31323500), (false, 72030, 1, 31222800), (true, 28478925049, 456, 209390141871757)),
   (137111, (true, 155025, 1, 28483260), (true, 526656601, 22, 11989909181355), (true, 25335713168585521, 942, 4032735148330781113777985))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 3 := rfl

end Rank3Cert38

#print axioms Rank3Cert38.on_curve
#print axioms Rank3Cert38.indep
#print axioms Rank3Cert38.count
