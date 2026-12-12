/-
  bsd/Rank3Cert62.lean — T39 cycle 2310 (goal G883): rank ≥ 3 for 1 congruent curve n ∈ 194001–196000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert62
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (194439, (true, 271663, 1, 98885332), (true, 2011072, 3, 1405360376), (false, 889616, 9, 14831181820))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 1 := rfl

end Rank3Cert62

#print axioms Rank3Cert62.on_curve
#print axioms Rank3Cert62.indep
#print axioms Rank3Cert62.count
