/-
  bsd/Rank3Cert46.lean — T39 cycle 1784 (goal G851): rank ≥ 3 for 2 congruent curves n ∈ 154001–156000,
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert46
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (154622, (true, 314678, 1, 153742680), (true, 1694173, 3, 1257700535), (true, 608409829381225, 56232, 8931639427663243970485)),
   (155062, (true, 12610862, 1, 44780024520), (true, 128884689, 20, 1282617754137), (true, 138960521, 10, 1627857287931))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 2 := rfl

end Rank3Cert46

#print axioms Rank3Cert46.on_curve
#print axioms Rank3Cert46.indep
#print axioms Rank3Cert46.count
