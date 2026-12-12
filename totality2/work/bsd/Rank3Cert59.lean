/-
  bsd/Rank3Cert59.lean — T39 cycle 2248 (goal G880): rank ≥ 3 for 1 congruent curve n ∈ 188001–190000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert59
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (189854, (true, 801378, 1, 696968448), (false, 62846, 1, 44911440), (true, 72145017, 2, 612753003219))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 1 := rfl

end Rank3Cert59

#print axioms Rank3Cert59.on_curve
#print axioms Rank3Cert59.indep
#print axioms Rank3Cert59.count
