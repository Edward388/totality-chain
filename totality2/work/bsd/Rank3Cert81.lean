/-
  bsd/Rank3Cert81.lean — T39 (goal G902): rank ≥ 3 for 1 congruent curve n ∈ 232001–234000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py, r3s_234000). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert81
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (232526, (true, 487424, 1, 299080320), (false, 28322, 11, 4734985248), (true, 771977038, 41, 18496288643952))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 1 := rfl

end Rank3Cert81

#print axioms Rank3Cert81.on_curve
#print axioms Rank3Cert81.indep
#print axioms Rank3Cert81.count
