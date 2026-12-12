/-
  bsd/Rank3Cert15.lean — T39 cycle 614 (goal G327): rank ≥ 3 for the congruent curve n = 48622,
  three points whose 2-descent images with E[2] span order 32 (blocks 48001–50000, tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert15
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (48622, (false, 42350, 1, 4915680), (false, 55223, 4, 182354235), (true, 12353369, 10, 39914270403))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 1 := rfl

end Rank3Cert15

#print axioms Rank3Cert15.on_curve
#print axioms Rank3Cert15.indep
#print axioms Rank3Cert15.count
