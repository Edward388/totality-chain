/-
  bsd/Rank2Cert742.lean — T39 cycle 1676 (goal G846): rank ≥ 2 for 3 of the 6 congruent curves in 149001–149200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert742
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (149073, (true, 3399375, 1, 6261532200), (true, 52709272225, 339, 11444242384214740)),
   (149089, (false, 11236, 1, 15758490), (false, 2624400, 17, 69670888020)),
   (149131, (true, 257372, 1, 106416366), (false, 20108303, 12, 33803448119))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert742

#print axioms Rank2Cert742.on_curve
#print axioms Rank2Cert742.indep
#print axioms Rank2Cert742.count
