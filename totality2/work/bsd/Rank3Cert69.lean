/-
  bsd/Rank3Cert69.lean — T39 cycle 2450 (goal G890): rank ≥ 3 for 1 congruent curve n ∈ 208001–210000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py, r3s_210000). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert69
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (208590, (true, 230640, 1, 47262600), (true, 1319506, 1, 1496654704), (false, 191250, 1, 36414000))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 1 := rfl

end Rank3Cert69

#print axioms Rank3Cert69.on_curve
#print axioms Rank3Cert69.indep
#print axioms Rank3Cert69.count
