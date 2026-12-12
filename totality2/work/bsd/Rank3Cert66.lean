/-
  bsd/Rank3Cert66.lean — T39 cycle 2390 (goal G886): rank ≥ 3 for the congruent curve n = 200974 (n ∈ 200001–202000),
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py, r3s_202000). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert66
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (200974, (true, 1188882, 1, 1277651856), (true, 19769742, 1, 87898013664), (true, 145721313, 8, 1752210156207))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 1 := rfl

end Rank3Cert66

#print axioms Rank3Cert66.on_curve
#print axioms Rank3Cert66.indep
#print axioms Rank3Cert66.count
