/-
  bsd/Rank3Cert29.lean — T39 cycle 1444 (goal G830): rank ≥ 3 for 10 congruent curves n ∈ 80015–84390,
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert29
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (80015, (true, 491985, 2, 262080975), (true, 12229009, 11, 26124981948), (true, 10250550025, 249, 908174735125100)),
   (80189, (true, 419813, 1, 267001068), (true, 429777, 2, 187526031), (true, 1560753, 4, 1110261993)),
   (81669, (false, 86247, 2, 92533707), (false, 1550883, 7, 4594125276), (false, 38773279443, 863, 9228006392052636)),
   (81959, (true, 133209, 1, 38326800), (true, 11518075281241, 49, 39090377907953835240), (true, 205688403269281, 49197, 779943430652973661720)),
   (82205, (false, 1845, 1, 3530100), (false, 60516, 1, 13686702), (true, 111005, 1, 24853200)),
   (82309, (true, 172197, 1, 62764296), (false, 156977573, 51, 1823861216764), (true, 2839741074786841, 150118, 114585411325090541662155)),
   (83159, (true, 5534937, 7, 8812721184), (true, 52722121, 16, 350219123205), (true, 60879147169, 315, 14882524835281928)),
   (83845, (false, 10404, 1, 8486094), (false, 16605, 1, 10590300), (true, 3706605, 1, 7134332100)),
   (84134, (true, 104222, 1, 19858104), (true, 529702, 1, 380626464), (true, 6906304, 9, 2943812080)),
   (84390, (false, 291, 1, 1439577), (false, 63504, 1, 14005656), (true, 126150, 1, 33303600))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 10 := rfl

end Rank3Cert29

#print axioms Rank3Cert29.on_curve
#print axioms Rank3Cert29.indep
#print axioms Rank3Cert29.count
