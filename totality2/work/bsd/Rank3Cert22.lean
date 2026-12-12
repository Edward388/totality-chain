/-
  bsd/Rank3Cert22.lean — T39 cycle 749 (goal G462): rank ≥ 3 for one congruent curve n ∈ 66001–68000,
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert22
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (67606, (true, 629442, 1, 496493976), (true, 206998, 1, 89013408), (true, 170093, 1, 64371153))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 1 := rfl

end Rank3Cert22

#print axioms Rank3Cert22.on_curve
#print axioms Rank3Cert22.indep
#print axioms Rank3Cert22.count
