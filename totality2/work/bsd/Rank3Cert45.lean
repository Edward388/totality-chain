/-
  bsd/Rank3Cert45.lean — T39 cycle 1726 (goal G848): rank ≥ 3 for 3 congruent curves n ∈ 152001–154000,
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert45
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (153439, (true, 231361, 1, 83289960), (true, 633737, 1, 489492276), (true, 48384601225, 291, 10251978547254920)),
   (153454, (true, 160178, 1, 18379152), (true, 74842096, 1, 647467538760), (true, 11643633, 8, 21342706743)),
   (153510, (false, 1806, 1, 6523272), (true, 277440, 1, 121726800), (true, 189525, 1, 48388725))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 3 := rfl

end Rank3Cert45

#print axioms Rank3Cert45.on_curve
#print axioms Rank3Cert45.indep
#print axioms Rank3Cert45.count
