/-
  bsd/Rank3Cert26.lean — T39 cycle 877 (goal G590): rank ≥ 3 for one congruent curve n ∈ 74001–76000,
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert26
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (75174, (false, 98, 1, 744184), (true, 77452, 1, 5189284), (true, 152626, 1, 51892840))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 1 := rfl

end Rank3Cert26

#print axioms Rank3Cert26.on_curve
#print axioms Rank3Cert26.indep
#print axioms Rank3Cert26.count
