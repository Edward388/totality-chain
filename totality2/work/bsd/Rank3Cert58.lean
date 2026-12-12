/-
  bsd/Rank3Cert58.lean — T39 cycle 2224 (goal G879): rank ≥ 3 for 2 congruent curves n ∈ 186001–188000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert58
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (186295, (false, 144400, 1, 44727900), (true, 7296881, 1, 19704449604), (false, 1213055, 9, 16566037300)),
   (187726, (true, 252333, 1, 84699777), (true, 216293, 1, 49963683), (false, 204687, 4, 1355747337))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 2 := rfl

end Rank3Cert58

#print axioms Rank3Cert58.on_curve
#print axioms Rank3Cert58.indep
#print axioms Rank3Cert58.count
