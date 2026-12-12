/-
  bsd/Rank3Cert11.lean — T39 cycle 563 (goal G277): rank ≥ 3 for 6 more congruent curves (n = 39630, 40397, 40406, 40710, 40885, 40894),
  three points whose 2-descent images with E[2] span order 32 (blocks 39001–41000, tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert11
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (39630, (false, 2420, 1, 1945900), (false, 26934, 1, 4770936), (false, 10830, 1, 3967200)),
   (40397, (true, 163125, 1, 63831900), (true, 1507072, 1, 1849459920), (true, 100868525, 49, 278107666080)),
   (40406, (false, 164738, 3, 131586056), (false, 15842, 11, 615366648), (true, 127094225, 44, 1129254949095)),
   (40710, (true, 62974, 1, 12056968), (false, 6900, 1, 3332700), (false, 1035, 1, 1309275)),
   (40885, (false, 39204, 1, 2297394), (false, 221, 3, 5470192), (false, 10829, 1, 4102644)),
   (40894, (false, 1694, 1, 1681680), (true, 374978, 1, 228249888), (false, 136367, 2, 33360327))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 6 := rfl

end Rank3Cert11

#print axioms Rank3Cert11.on_curve
#print axioms Rank3Cert11.indep
#print axioms Rank3Cert11.count
