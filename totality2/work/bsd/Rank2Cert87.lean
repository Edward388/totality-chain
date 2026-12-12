/-
  bsd/Rank2Cert87.lean — T39 cycle 437 (goal G154): rank ≥ 2 for 3 of the 6 congruent curves in 18001–18200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert87
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (18042, (true, 1564513, 8, 1320412015), (true, 37648513, 44, 86197871935)),
   (18051, (false, 1829883, 13, 3301830576), (false, 135168, 7, 321368256)),
   (18161, (true, 105625, 1, 33816900), (true, 2641610972, 211, 129253643184666))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert87

#print axioms Rank2Cert87.on_curve
#print axioms Rank2Cert87.indep
#print axioms Rank2Cert87.count
