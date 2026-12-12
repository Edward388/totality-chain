/-
  bsd/Rank3Cert7.lean — T39 cycle 517 (goal G233): rank ≥ 3 for 5 more congruent curves (n = 30270, 32039, 32318, 32599, 32893),
  three points whose 2-descent images with E[2] span order 32 (blocks 30001–33000, tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert7
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (30270, (true, 32805, 1, 2290275), (false, 1470, 1, 1159200), (true, 383070, 1, 236350800)),
   (32039, (true, 32761, 1, 1238040), (true, 59248, 1, 12131028), (true, 641447, 1, 513096144)),
   (32318, (true, 1322893, 1, 1521098865), (true, 319225, 2, 164911635), (true, 32096350, 1, 181837415760)),
   (32599, (true, 10843849, 1, 35708633400), (true, 27001072, 27, 66605031836), (false, 1030225, 61, 123115951560)),
   (32893, (true, 35557, 1, 2546340), (true, 451612, 3, 229193090), (true, 56406784098025, 40854, 97262725645790177005))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 5 := rfl

end Rank3Cert7

#print axioms Rank3Cert7.on_curve
#print axioms Rank3Cert7.indep
#print axioms Rank3Cert7.count
