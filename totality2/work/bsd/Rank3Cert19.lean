/-
  bsd/Rank3Cert19.lean — T39 cycle 681 (goal G393): rank ≥ 3 for four congruent curves n ∈ 60001–62000,
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert19
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (60006, (false, 3362, 1, 3473848), (true, 337842, 1, 193245624), (true, 5361193, 2, 12400993333)),
   (60229, (false, 44100, 1, 8614410), (false, 54692, 1, 5899278), (true, 475632481, 56, 9520104481425)),
   (60415, (true, 69660, 1, 9152550), (true, 30525625, 9, 166472780500), (true, 5337968900574025, 98417, 387648994226103089645100)),
   (61815, (true, 62400, 1, 2129400), (true, 255025, 1, 124947100), (false, 24336, 1, 8864388))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 4 := rfl

end Rank3Cert19

#print axioms Rank3Cert19.on_curve
#print axioms Rank3Cert19.indep
#print axioms Rank3Cert19.count
