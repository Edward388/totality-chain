/-
  bsd/Rank3Cert43.lean — T39 cycle 1684 (goal G846): rank ≥ 3 for 3 congruent curves n ∈ 148001–150000,
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert43
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (148215, (true, 1311025, 1, 1491499900), (false, 136161, 1, 21604212), (true, 2175025, 1, 3200263100)),
   (148774, (true, 100020001, 24, 515858630705), (false, 181510850, 57, 6035620923640), (false, 1396169603, 1733, 16695181092364119)),
   (149495, (true, 331052545, 9, 6019420411900), (true, 32638369, 10, 165753377097), (true, 344328745, 17, 6338902267200))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 3 := rfl

end Rank3Cert43

#print axioms Rank3Cert43.on_curve
#print axioms Rank3Cert43.indep
#print axioms Rank3Cert43.count
