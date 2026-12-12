/-
  bsd/Rank3Cert42.lean — T39 cycle 1664 (goal G845): rank ≥ 3 for 1 congruent curve n ∈ 146001–148000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert42
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (147934, (false, 5491, 1, 10954545), (true, 1211913, 2, 1164312507), (false, 911259, 5, 3421594461))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 1 := rfl

end Rank3Cert42

#print axioms Rank3Cert42.on_curve
#print axioms Rank3Cert42.indep
#print axioms Rank3Cert42.count
