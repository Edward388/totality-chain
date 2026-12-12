/-
  bsd/Rank2Cert562.lean — T39 cycle 1300 (goal G784): rank ≥ 2 for 5 of the 12 congruent curves in 113001–113200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert562
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (113033, (false, 26896, 5, 463414308), (true, 1444259557319985025, 3511547, 454758837125397666602636520)),
   (113035, (true, 7207785, 2, 19312859475), (true, 1627219140625, 1588, 2043625815262565625)),
   (113105, (true, 15367321225, 358, 632353450205475), (true, 283771345160321041, 477774, 150538581352308797557254289)),
   (113106, (false, 14253134, 15, 79595263664), (false, 665364, 5, 2241745884)),
   (113113, (true, 1880433, 4, 700060425), (true, 14080817, 4, 52399187625))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert562

#print axioms Rank2Cert562.on_curve
#print axioms Rank2Cert562.indep
#print axioms Rank2Cert562.count
