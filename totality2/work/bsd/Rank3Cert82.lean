/-
  bsd/Rank3Cert82.lean — T39 (goal G903): rank ≥ 3 for 3 congruent curves n ∈ 234001–236000,
  three points whose 2-descent images with E[2] span order 32 (tools/rank3scan.py, r3s_236000). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert82
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (234069, (true, 31839093, 1, 179650857672), (true, 46652793, 4, 317623475763), (true, 4201995715129, 2322, 8215905522018894245)),
   (234255, (true, 235225, 1, 10349900), (true, 472305, 1, 281851200), (true, 5410545, 1, 12573439200)),
   (235911, (true, 603612, 1, 431660826), (true, 259233, 1, 54713412), (true, 3196432369, 102, 115769940555295))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 3 := rfl

end Rank3Cert82

#print axioms Rank3Cert82.on_curve
#print axioms Rank3Cert82.indep
#print axioms Rank3Cert82.count
