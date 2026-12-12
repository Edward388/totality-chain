/-
  bsd/Rank3Cert36.lean — T39 cycle 1524 (goal G837): rank ≥ 3 for 3 congruent curves n ∈ 132001–134000,
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert36
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (132046, (true, 323008, 1, 167537328), (true, 7395858, 7, 9742810272), (true, 398647018225, 1694, 78190044575194455)),
   (132405, (false, 44100, 1, 26217450), (false, 66339, 1, 29513484), (false, 56355, 1, 28442700)),
   (132559, (true, 3114223, 3, 5076454292), (false, 3337929, 65, 1023214689756), (true, 320159449, 33, 5113242171820))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 3 := rfl

end Rank3Cert36

#print axioms Rank3Cert36.on_curve
#print axioms Rank3Cert36.indep
#print axioms Rank3Cert36.count
