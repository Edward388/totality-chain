/-
  bsd/Rank3Cert41.lean — T39 cycle 1644 (goal G844): rank ≥ 3 for 1 congruent curve n ∈ 144001–146000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert41
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (145439, (true, 187489, 1, 51232560), (false, 19663, 4, 326294871), (false, 42677775, 23, 418199923680))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 1 := rfl

end Rank3Cert41

#print axioms Rank3Cert41.on_curve
#print axioms Rank3Cert41.indep
#print axioms Rank3Cert41.count
