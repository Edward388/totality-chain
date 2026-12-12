/-
  bsd/Rank3Cert3.lean — T39 cycle 447 (goal G164): rank ≥ 3 for 4 more congruent curves (n = 17958, 18221, 19046, 19726),
  three points whose 2-descent images with E[2] span order 32 (blocks 17801–20000, tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert3
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (17958, (true, 30258, 1, 4236120), (false, 15842, 1, 1064440), (true, 1252753, 4, 1364783545)),
   (18221, (false, 171, 1, 238260), (true, 525532, 1, 380747934), (true, 3171961, 4, 5625350835)),
   (19046, (true, 22898, 1, 1923432), (true, 4114025, 2, 8343070485), (true, 6709887219025, 524, 17380917529444250535)),
   (19726, (false, 19600, 1, 311640), (false, 51842, 3, 38660608), (true, 22882048, 1, 109456656288))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 4 := rfl

end Rank3Cert3

#print axioms Rank3Cert3.on_curve
#print axioms Rank3Cert3.indep
#print axioms Rank3Cert3.count
