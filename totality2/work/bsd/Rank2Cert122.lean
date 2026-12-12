/-
  bsd/Rank2Cert122.lean — T39 cycle 474 (goal G191): rank ≥ 2 for 3 of the 9 congruent curves in 25001–25200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert122
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (25049, (true, 565213013575681, 52438, 13337342391998979769305), (true, 4533343597225, 3116, 9638335582045944555)),
   (25177, (false, 134657, 3, 66874600), (true, 854373379906886401, 4225315, 671589748821833458751496024)),
   (25194, (true, 229957, 3, 18363709), (true, 98838, 1, 30046752))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert122

#print axioms Rank2Cert122.on_curve
#print axioms Rank2Cert122.indep
#print axioms Rank2Cert122.count
