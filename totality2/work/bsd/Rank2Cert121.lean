/-
  bsd/Rank2Cert121.lean — T39 cycle 472 (goal G189): rank ≥ 2 for 3 of the 9 congruent curves in 24801–25000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert121
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (24817, (true, 7316208, 7, 19513974180), (false, 2347499375, 762, 688844405942225)),
   (24889, (true, 1418053941901249, 23821, 53397089684666465576040), (true, 1393956838411017049, 4554480, 1528747045701029635272936157)),
   (24905, (false, 495616, 13, 2942482752), (true, 50520607606225, 5551, 359048186567682393900))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert121

#print axioms Rank2Cert121.on_curve
#print axioms Rank2Cert121.indep
#print axioms Rank2Cert121.count
