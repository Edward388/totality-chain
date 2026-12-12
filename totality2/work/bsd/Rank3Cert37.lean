/-
  bsd/Rank3Cert37.lean — T39 cycle 1544 (goal G839): rank ≥ 3 for 2 congruent curves n ∈ 134001–136000,
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert37
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (134246, (true, 207088, 1, 71755992), (true, 165292, 1, 39206196), (true, 15098246, 7, 52805664960)),
   (134805, (true, 135531, 1, 5157504), (false, 38475, 1, 25342200), (false, 51600, 1, 28289700))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 2 := rfl

end Rank3Cert37

#print axioms Rank3Cert37.on_curve
#print axioms Rank3Cert37.indep
#print axioms Rank3Cert37.count
