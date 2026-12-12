/-
  bsd/Rank3Cert73.lean — T39 (goal G894): rank ≥ 3 for 1 congruent curve n ∈ 216001–218000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py, r3s_218000). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert73
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (216039, (true, 314433, 1, 128108988), (true, 28654609, 9, 121463102980), (false, 13957343, 24, 461962664911))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 1 := rfl

end Rank3Cert73

#print axioms Rank3Cert73.on_curve
#print axioms Rank3Cert73.indep
#print axioms Rank3Cert73.count
