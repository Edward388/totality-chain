/-
  bsd/Rank3Cert4.lean — T39 cycle 473 (goal G190): rank ≥ 3 for 10 more congruent curves (n = 20366, 20774, 20909, 21414, 22134, 23359, 23405, 23709, 24190, 24414),
  three points whose 2-descent images with E[2] span order 32 (blocks 20001–25000, tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert4
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (20366, (true, 62866, 1, 14912400), (true, 169362, 1, 69192816), (true, 2958850, 3, 5079833920)),
   (20774, (true, 28717, 1, 3359889), (false, 4212, 1, 1320228), (true, 194633, 2, 77647653)),
   (20909, (true, 94192, 1, 28186956), (true, 21141, 1, 454140), (true, 1599388, 3, 2008647298)),
   (21414, (true, 22188, 1, 865332), (false, 21218, 1, 421064), (false, 825600, 7, 588425760)),
   (22134, (false, 84, 1, 202860), (true, 46818, 1, 8926632), (true, 24684, 1, 1716660)),
   (23359, (true, 28400, 1, 2722140), (true, 124609, 1, 43207200), (true, 564592, 1, 423867444)),
   (23405, (true, 37845, 1, 5785500), (true, 4890605, 1, 10815308400), (true, 297724, 3, 114802982)),
   (23709, (true, 24843, 1, 1169532), (false, 20667, 1, 1670292), (false, 5440701, 17, 9715018320)),
   (24190, (false, 9610, 1, 2176200), (false, 7139, 1, 1952841), (true, 3616569, 2, 6875268147)),
   (24414, (true, 99372, 1, 30365244), (false, 9386, 1, 2183480), (false, 24336, 1, 304200))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 10 := rfl

end Rank3Cert4

#print axioms Rank3Cert4.on_curve
#print axioms Rank3Cert4.indep
#print axioms Rank3Cert4.count
