/-
  bsd/Rank3Cert77.lean — T39 (goal G898): rank ≥ 3 for 1 congruent curve n ∈ 224001–226000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py, r3s_226000). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert77
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (225301, (false, 16452, 1, 28821162), (true, 35295481, 12, 82577850355), (true, 33815164321, 186, 6050788953599735))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 1 := rfl

end Rank3Cert77

#print axioms Rank3Cert77.on_curve
#print axioms Rank3Cert77.indep
#print axioms Rank3Cert77.count
