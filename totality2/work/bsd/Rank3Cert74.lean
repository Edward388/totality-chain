/-
  bsd/Rank3Cert74.lean — T39 (goal G895): rank ≥ 3 for 3 congruent curves n ∈ 218001–220000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py, r3s_220000). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert74
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (218285, (false, 3725, 1, 13320600), (true, 525591617866225, 27468, 11442755396379971796425), (true, 38680971054796225, 296758, 6601599036177618219503175)),
   (218454, (true, 272322, 1, 84849336), (true, 247254, 1, 57587040), (true, 102778122, 17, 822208779216)),
   (218926, (true, 219122, 1, 4337424), (true, 234226, 1, 40298160), (true, 5664978, 1, 13473263232))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 3 := rfl

end Rank3Cert74

#print axioms Rank3Cert74.on_curve
#print axioms Rank3Cert74.indep
#print axioms Rank3Cert74.count
