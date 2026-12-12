/-
  bsd/Rank3Cert30.lean — T39 cycle 1444 (goal G830): rank ≥ 3 for 10 congruent curves n ∈ 85470–91910,
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert30
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (85470, (false, 770, 1, 2371600), (true, 89100, 1, 7514100), (true, 92400, 1, 10672200)),
   (86086, (false, 78650, 1, 9815520), (true, 112112, 1, 24048024), (true, 1137150, 1, 1209145560)),
   (86790, (true, 87846, 1, 4024944), (false, 86490, 1, 2120400), (true, 209484, 1, 87263748)),
   (88206, (false, 85683, 1, 6131151), (true, 1452025, 4, 411503885), (true, 11140225, 8, 32055194305)),
   (88502, (true, 229900, 1, 101737020), (true, 306850, 1, 162753240), (false, 61650, 1, 15765960)),
   (89286, (true, 786258, 1, 692674488), (true, 348486, 1, 198853920), (false, 79764, 1, 11331180)),
   (90174, (false, 798, 1, 2547216), (false, 28322, 1, 14407568), (false, 44688, 1, 16556904)),
   (90597, (true, 1221025, 2, 1288439945), (false, 190463, 2, 134548505), (false, 17887077, 29, 313234283700)),
   (91749, (false, 35301, 1, 15911280), (false, 43197, 1, 16823268), (false, 2286144, 5, 281735496)),
   (91910, (true, 96446, 1, 9077544), (true, 532350, 1, 382582200), (true, 836381, 1, 760270329))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 10 := rfl

end Rank3Cert30

#print axioms Rank3Cert30.on_curve
#print axioms Rank3Cert30.indep
#print axioms Rank3Cert30.count
