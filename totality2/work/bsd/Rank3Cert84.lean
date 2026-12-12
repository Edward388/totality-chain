/-
  bsd/Rank3Cert84.lean — T39 (goal G905): rank ≥ 3 for 2 congruent curves n ∈ 238001–240000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py, r3s_240000). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert84
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (238791, (false, 23975, 1, 36787240), (true, 629223, 1, 461783448), (false, 2423393, 621, 143355077223904)),
   (239246, (false, 13454, 1, 27706560), (true, 248768, 1, 33999888), (true, 16615246, 7, 47994561840))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 2 := rfl

end Rank3Cert84

#print axioms Rank3Cert84.on_curve
#print axioms Rank3Cert84.indep
#print axioms Rank3Cert84.count
