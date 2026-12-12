/-
  bsd/Rank3Cert60.lean — T39 cycle 2269 (goal G881): rank ≥ 3 for 2 congruent curves n ∈ 190001–192000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert60
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (190390, (true, 436810, 1, 259828800), (true, 580810, 1, 418183200), (true, 9931369, 6, 22649441003)),
   (191406, (true, 735402, 1, 608912856), (true, 1005100, 1, 989219420), (false, 164331, 1, 39784005))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 2 := rfl

end Rank3Cert60

#print axioms Rank3Cert60.on_curve
#print axioms Rank3Cert60.indep
#print axioms Rank3Cert60.count
