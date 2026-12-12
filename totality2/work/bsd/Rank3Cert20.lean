/-
  bsd/Rank3Cert20.lean — T39 cycle 695 (goal G408): rank ≥ 3 for one congruent curve n ∈ 62001–64000,
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert20
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (63005, (true, 1099805, 1, 1151488800), (true, 590839732921, 2268, 379736774111073581), (true, 47986723290025, 16258, 311755409151427890675))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 1 := rfl

end Rank3Cert20

#print axioms Rank3Cert20.on_curve
#print axioms Rank3Cert20.indep
#print axioms Rank3Cert20.count
