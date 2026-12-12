/-
  bsd/Rank3Cert25.lean — T39 cycle 845 (goal G555): rank ≥ 3 for three congruent curves n ∈ 72001–74000,
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert25
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (72854, (false, 12482, 3, 73241848), (false, 410114, 3, 327626920), (false, 1930850, 27, 73751015240)),
   (73055, (false, 70756, 1, 4836678), (false, 1299600, 13, 13996583700), (true, 80233295, 23, 629811285600)),
   (73151, (true, 714025, 1, 600176460), (true, 140777, 1, 45129084), (true, 242730626329, 152, 119584897923721725))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 3 := rfl

end Rank3Cert25

#print axioms Rank3Cert25.on_curve
#print axioms Rank3Cert25.indep
#print axioms Rank3Cert25.count
