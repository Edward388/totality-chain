/-
  bsd/Rank3Cert50.lean — T39 cycle 1954 (goal G858): rank ≥ 3 for 2 congruent curves n ∈ 162001–164000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert50
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (162285, (true, 230640, 1, 78705900), (true, 1055725, 1, 1071848800), (true, 45769039969, 342, 8909924043120553)),
   (163590, (false, 1140, 1, 5523300), (true, 176890, 1, 28302400), (true, 193914, 1, 45849888))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 2 := rfl

end Rank3Cert50

#print axioms Rank3Cert50.on_curve
#print axioms Rank3Cert50.indep
#print axioms Rank3Cert50.count
