/-
  bsd/Rank3Cert49.lean — T39 cycle 1934 (goal G857): rank ≥ 3 for 3 congruent curves n ∈ 160001–162000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert49
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (160701, (false, 8349, 1, 14663880), (false, 1173, 1, 5503716), (true, 22917418225, 304, 2642289119699255)),
   (160805, (false, 129600, 1, 34270200), (true, 345550921, 46, 1119402235581), (true, 5679883225, 142, 351458345709525)),
   (160854, (true, 863532, 1, 788404716), (true, 702678, 1, 573385248), (true, 61934604, 1, 487414655100))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 3 := rfl

end Rank3Cert49

#print axioms Rank3Cert49.on_curve
#print axioms Rank3Cert49.indep
#print axioms Rank3Cert49.count
