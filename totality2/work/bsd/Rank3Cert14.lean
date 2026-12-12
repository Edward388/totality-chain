/-
  bsd/Rank3Cert14.lean — T39 cycle 603 (goal G316): rank ≥ 3 for 6 more congruent curves (n = 45118, 46246, 46274, 46754, 47094, 47957),
  three points whose 2-descent images with E[2] span order 32 (blocks 45001–48000, tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert14
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (45118, (true, 46818, 1, 2705040), (true, 57492657, 32, 259456170135), (true, 2375266414257025, 114962, 112055502124249252677855)),
   (46246, (true, 57798, 1, 8334768), (false, 51842, 9, 852822152), (true, 1918318500723769, 49858, 83868685832694965951565)),
   (46274, (true, 46818, 1, 1539792), (false, 4802, 1, 3189312), (false, 28224, 1, 6160560)),
   (46754, (true, 116162, 1, 36242544), (false, 28322, 1, 6260352), (false, 13968, 7, 270753384)),
   (47094, (true, 80802, 1, 18664056), (true, 61206, 1, 9671760), (true, 118581, 1, 37475685)),
   (47957, (false, 868, 1, 1412670), (false, 3757, 1, 2930460), (false, 36535652, 33, 225566155970))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 6 := rfl

end Rank3Cert14

#print axioms Rank3Cert14.on_curve
#print axioms Rank3Cert14.indep
#print axioms Rank3Cert14.count
