/-
  bsd/Rank3Cert68.lean — T39 cycle 2410 (goal G888): rank ≥ 3 for 3 congruent curves n ∈ 204001–206000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py, r3s_206000). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert68
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (204126, (false, 9438, 1, 19809504), (true, 286650, 1, 107747640), (false, 57215769338, 701, 19707367395211496)),
   (204470, (false, 74420, 1, 51953700), (true, 741934, 1, 614321352), (false, 1571150, 3, 1200921400)),
   (205933, (false, 56875, 1, 47201700), (true, 193179259, 5, 2684024404152), (false, 1660239, 80, 1698207996009))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 3 := rfl

end Rank3Cert68

#print axioms Rank3Cert68.on_curve
#print axioms Rank3Cert68.indep
#print axioms Rank3Cert68.count
