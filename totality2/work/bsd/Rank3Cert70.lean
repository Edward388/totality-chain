/-
  bsd/Rank3Cert70.lean — T39 cycle 2469 (goal G891): rank ≥ 3 for 1 congruent curve n ∈ 210001–212000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py, r3s_212000). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert70
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (211055, (true, 284089, 1, 101357412), (true, 247536, 1, 64352484), (true, 1756029025, 77, 51626099271300))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 1 := rfl

end Rank3Cert70

#print axioms Rank3Cert70.on_curve
#print axioms Rank3Cert70.indep
#print axioms Rank3Cert70.count
