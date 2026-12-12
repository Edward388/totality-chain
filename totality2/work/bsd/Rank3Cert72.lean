/-
  bsd/Rank3Cert72.lean — T39 cycle 2508 (goal G893): rank ≥ 3 for 3 congruent curves n ∈ 214001–216000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py, r3s_216000). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert72
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (214214, (true, 218750, 1, 20727000), (true, 251878, 1, 66495792), (true, 466092, 1, 282607116)),
   (214430, (false, 33620, 1, 38831100), (true, 44430921, 2, 296105882331), (false, 12199220, 9, 43182349100)),
   (215710, (false, 48400, 1, 46246200), (true, 801900, 1, 691623900), (false, 4747210, 89, 3722783992200))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 3 := rfl

end Rank3Cert72

#print axioms Rank3Cert72.on_curve
#print axioms Rank3Cert72.indep
#print axioms Rank3Cert72.count
