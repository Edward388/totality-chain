/-
  bsd/Rank3Cert16.lean — T39 cycle 635 (goal G348): rank ≥ 3 for seven congruent curves n ∈ 50001–54000,
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert16
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (50061, (true, 62197, 1, 9205156), (false, 38148, 1, 6331446), (false, 164, 35, 785339666)),
   (50583, (true, 5720871, 5, 13344895044), (false, 1192464, 5, 459652284), (true, 352876225, 58, 5807172188935)),
   (50629, (false, 900, 1, 1518630), (true, 3806237, 7, 5631806844), (true, 4689914315641, 8786, 5614315397238380805)),
   (51359, (true, 174087, 1, 69402684), (true, 559728, 1, 416993772), (false, 41216, 1, 6221040)),
   (51590, (true, 59290, 1, 7114800), (true, 52094, 1, 1649928), (true, 197516, 1, 84734364)),
   (51933, (true, 53067, 1, 2513700), (false, 151725, 23, 10700917920), (true, 30920642834302225, 282124, 5388365280109407205748615)),
   (53605, (true, 60400, 1, 6840300), (true, 680805, 1, 559994400), (true, 16049089225, 458, 1450732718185725))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 7 := rfl

end Rank3Cert16

#print axioms Rank3Cert16.on_curve
#print axioms Rank3Cert16.indep
#print axioms Rank3Cert16.count
