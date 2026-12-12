/-
  bsd/Rank2Cert1122.lean — T39 cycle 2600 (goal G898): rank ≥ 2 for 2 of the 7 congruent curves in 225001–225200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1122
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (225097, (true, 5236268451064225, 25461, 378760039755827261838040), (false, 284795033, 167, 105833093436840)),
   (225147, (true, 46116288, 11, 252685504440), (true, 2524560025, 102, 47305817782795))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1122

#print axioms Rank2Cert1122.on_curve
#print axioms Rank2Cert1122.indep
#print axioms Rank2Cert1122.count
