/-
  bsd/Rank3Cert10.lean — T39 cycle 552 (goal G266): rank ≥ 3 for 2 more congruent curves (n = 37862, 38982),
  three points whose 2-descent images with E[2] span order 32 (blocks 37001–39000, tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert10
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (37862, (true, 69938, 1, 15550920), (false, 22399619, 25, 36115547721), (true, 55300654746481, 20320, 394465311041893994121)),
   (38982, (false, 3650, 1, 2344760), (false, 18818, 1, 4683160), (true, 83265625, 2, 759797495875))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 2 := rfl

end Rank3Cert10

#print axioms Rank3Cert10.on_curve
#print axioms Rank3Cert10.indep
#print axioms Rank3Cert10.count
