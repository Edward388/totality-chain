/-
  bsd/Rank3Cert40.lean — T39 cycle 1624 (goal G843): rank ≥ 3 for 4 congruent curves n ∈ 142001–144000,
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert40
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (142071, (true, 142129, 1, 1530620), (false, 19343, 1, 19575116), (true, 768732, 1, 662393466)),
   (142222, (true, 142578, 1, 3802080), (true, 217328, 1, 76608120), (true, 643025, 2, 240362745)),
   (143021, (true, 4400892, 1, 9227448054), (true, 2948089, 4, 3191379315), (true, 550431100, 21, 12828751087130)),
   (143526, (false, 54150, 1, 30930480), (true, 251826, 1, 103838040), (true, 97695325522, 761, 16046430007233736))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 4 := rfl

end Rank3Cert40

#print axioms Rank3Cert40.on_curve
#print axioms Rank3Cert40.indep
#print axioms Rank3Cert40.count
