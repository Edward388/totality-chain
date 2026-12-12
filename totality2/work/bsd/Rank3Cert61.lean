/-
  bsd/Rank3Cert61.lean — T39 cycle 2288 (goal G882): rank ≥ 3 for 1 congruent curve n ∈ 192001–194000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert61
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (192270, (false, 14400, 1, 23007600), (false, 25230, 1, 30276000), (true, 617100, 1, 460637100))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 1 := rfl

end Rank3Cert61

#print axioms Rank3Cert61.on_curve
#print axioms Rank3Cert61.indep
#print axioms Rank3Cert61.count
