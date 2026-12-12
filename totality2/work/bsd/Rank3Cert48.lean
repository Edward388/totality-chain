/-
  bsd/Rank3Cert48.lean — T39 cycle 1914 (goal G856): rank ≥ 3 for 4 congruent curves n ∈ 158001–160000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert48
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (158070, (true, 178605, 1, 35139825), (true, 542124, 1, 381816468), (true, 332706, 1, 168864696)),
   (158774, (true, 447458, 1, 279838152), (true, 174262, 1, 29980896), (false, 52052, 1, 34222188)),
   (159310, (false, 890, 1, 4752600), (true, 94603529, 22, 533136948933), (true, 148669249, 16, 1743183840543)),
   (159999, (true, 160801, 1, 6432040), (true, 207088, 1, 59830372), (true, 255873, 1, 101004912))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 4 := rfl

end Rank3Cert48

#print axioms Rank3Cert48.on_curve
#print axioms Rank3Cert48.indep
#print axioms Rank3Cert48.count
