/-
  bsd/Rank3Cert83.lean — T39 (goal G904): rank ≥ 3 for 1 congruent curve n ∈ 236001–238000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py, r3s_238000). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert83
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (236910, (false, 11094, 1, 24925896), (false, 14900, 1, 28861300), (false, 128370240, 137, 50358831771600))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 1 := rfl

end Rank3Cert83

#print axioms Rank3Cert83.on_curve
#print axioms Rank3Cert83.indep
#print axioms Rank3Cert83.count
