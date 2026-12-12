/-
  bsd/Rank3Cert78.lean — T39 (goal G899): rank ≥ 3 for 1 congruent curve n ∈ 226001–228000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py, r3s_228000). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert78
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (226005, (true, 390000, 1, 198490500), (true, 257725, 1, 62884900), (true, 19829209, 2, 88207655723))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 1 := rfl

end Rank3Cert78

#print axioms Rank3Cert78.on_curve
#print axioms Rank3Cert78.indep
#print axioms Rank3Cert78.count
