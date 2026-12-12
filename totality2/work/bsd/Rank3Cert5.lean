/-
  bsd/Rank3Cert5.lean — T39 cycle 492 (goal G209): rank ≥ 3 for 6 more congruent curves (n = 26013, 26245, 26565, 27613, 28007, 28221),
  three points whose 2-descent images with E[2] span order 32 (blocks 25001–28600, tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert5
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (26013, (true, 58812, 1, 12791610), (true, 89088, 1, 25431840), (false, 136367, 4, 145213145)),
   (26245, (false, 324, 1, 472374), (false, 13456, 1, 2613828), (true, 180625, 2, 62468625)),
   (26565, (false, 539, 1, 616616), (false, 644, 1, 673946), (true, 38115, 1, 5336100)),
   (27613, (true, 59059225, 26, 430604067915), (true, 102254013, 49, 787207193760), (true, 1394241919523401, 25580, 52055992790359971406149)),
   (28007, (true, 10063207, 1, 31922943360), (true, 27888112, 3, 147268862020), (true, 90447270682129, 35960, 788219049824960938617)),
   (28221, (true, 28227, 1, 97776), (true, 29808, 1, 1656828), (false, 4347069, 17, 14387932440))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 6 := rfl

end Rank3Cert5

#print axioms Rank3Cert5.on_curve
#print axioms Rank3Cert5.indep
#print axioms Rank3Cert5.count
