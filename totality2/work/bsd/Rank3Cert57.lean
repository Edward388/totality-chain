/-
  bsd/Rank3Cert57.lean — T39 cycle 2184 (goal G877): rank ≥ 3 for 1 congruent curve n ∈ 182001–184000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert57
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (182005, (true, 356445, 1, 182975100), (false, 142400, 1, 42773400), (false, 4075844, 5, 4083481446))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 1 := rfl

end Rank3Cert57

#print axioms Rank3Cert57.on_curve
#print axioms Rank3Cert57.indep
#print axioms Rank3Cert57.count
