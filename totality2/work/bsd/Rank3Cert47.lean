/-
  bsd/Rank3Cert47.lean — T39 cycle 1886 (goal G855): rank ≥ 3 for 1 congruent curve n ∈ 156001–158000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert47
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (157591, (false, 86903, 1, 38754696), (true, 9697303, 1, 30193891728), (true, 260273689, 23, 3977776356840))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 1 := rfl

end Rank3Cert47

#print axioms Rank3Cert47.on_curve
#print axioms Rank3Cert47.indep
#print axioms Rank3Cert47.count
