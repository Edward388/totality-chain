/-
  bsd/Rank3Cert51.lean — T39 cycle 2012 (goal G868): rank ≥ 3 for 1 congruent curve n ∈ 164001–166000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert51
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (165990, (false, 7290, 1, 14158800), (true, 288684, 1, 126903348), (true, 185394, 1, 35553672))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 1 := rfl

end Rank3Cert51

#print axioms Rank3Cert51.on_curve
#print axioms Rank3Cert51.indep
#print axioms Rank3Cert51.count
