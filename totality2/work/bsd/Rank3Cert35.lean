/-
  bsd/Rank3Cert35.lean — T39 cycle 1484 (goal G835): rank ≥ 3 for 4 congruent curves n ∈ 128001–130000,
  three points each whose 2-descent images with E[2] span order 32 (tools/rank3scan.py). Lean 4 core, rfl.
-/
import bsd.Rank3Cert2

namespace Rank3Cert35
open Rank3Cert2

def rows : List (Nat × Pt × Pt × Pt) := [
   (128030, (true, 566636, 1, 415506084), (true, 243670, 1, 102341400), (true, 302080, 1, 150379200)),
   (128935, (true, 35352049, 12, 178872229943), (true, 216119401, 36, 2014909519051), (true, 105069981025, 561, 31415457175183900)),
   (129630, (false, 57600, 1, 27871200), (true, 133206, 1, 11189304), (true, 144150, 1, 23938200)),
   (129935, (true, 637065, 2, 294047325), (true, 649893049, 17, 16540043887068), (true, 2260527025, 123, 53064680671900))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all onRow = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow3 = true := rfl
theorem count : rows.length = 4 := rfl

end Rank3Cert35

#print axioms Rank3Cert35.on_curve
#print axioms Rank3Cert35.indep
#print axioms Rank3Cert35.count
