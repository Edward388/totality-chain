/-
  bsd/Rank3Cert67.lean — T39 cycle 2392 (goal G887): rank ≥ 3 for 4 congruent curves n ∈ 202001–204000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py, r3s_204000). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert67
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (202279, (true, 388796, 1, 207033870), (true, 90421081, 6, 857021208875), (false, 7641872, 23, 295050274428)),
   (202623, (true, 26126448, 1, 133538807340), (true, 131408367, 23, 871439557680), (true, 2631697801, 45, 133355312136424)),
   (202742, (false, 160867, 1, 49491225), (true, 3396753, 4, 1857005625), (true, 7478674, 5, 15038545032)),
   (202935, (false, 3735, 1, 12400200), (false, 99600, 1, 55800900), (true, 4168639225, 67, 262642905925300))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 4 := rfl

end Rank3Cert67

#print axioms Rank3Cert67.on_curve
#print axioms Rank3Cert67.indep
#print axioms Rank3Cert67.count
