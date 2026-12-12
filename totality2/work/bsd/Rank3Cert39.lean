/-
  bsd/Rank3Cert39.lean — T39 cycle 1604 (goal G842): rank ≥ 3 for 2 congruent curves n ∈ 140001–142000,
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert39
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (141141, (false, 4653, 1, 9622404), (true, 141267, 1, 2242044), (false, 13013, 1, 16032016)),
   (141661, (false, 24336, 1, 21770580), (true, 190333, 1, 55457688), (true, 6558721, 6, 10562037785))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 2 := rfl

end Rank3Cert39

#print axioms Rank3Cert39.on_curve
#print axioms Rank3Cert39.indep
#print axioms Rank3Cert39.count
