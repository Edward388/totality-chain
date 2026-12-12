/-
  bsd/Rank3Cert53.lean — T39 cycle 2098 (goal G873): rank ≥ 3 for 2 congruent curves n ∈ 174001–176000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert53
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (174709, (true, 796348, 1, 693334698), (false, 331091099, 45, 2268514203524), (true, 1843296255904059961, 194036, 2502591390898451722338120045)),
   (175630, (false, 3136, 1, 9833712), (true, 365170, 1, 193471200), (true, 324626, 1, 155551824))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 2 := rfl

end Rank3Cert53

#print axioms Rank3Cert53.on_curve
#print axioms Rank3Cert53.indep
#print axioms Rank3Cert53.count
