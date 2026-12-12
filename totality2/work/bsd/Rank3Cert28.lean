/-
  bsd/Rank3Cert28.lean — T39 cycle 927 (goal G618): rank ≥ 3 for one congruent curve n ∈ 78001–80000,
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert28
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (78526, (true, 87362, 1, 11316096), (false, 8848, 1, 7339416), (false, 52983, 2, 71264571))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 1 := rfl

end Rank3Cert28

#print axioms Rank3Cert28.on_curve
#print axioms Rank3Cert28.indep
#print axioms Rank3Cert28.count
