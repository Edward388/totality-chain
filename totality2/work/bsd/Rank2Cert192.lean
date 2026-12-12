/-
  bsd/Rank2Cert192.lean — T39 cycle 553 (goal G267): rank ≥ 2 for 4 of the 7 congruent curves in 39001–39200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert192
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (39065, (false, 625, 1, 976500), (true, 38520004185, 209, 7552712259838200)),
   (39130, (true, 142814, 1, 51905112), (false, 9516650, 21, 44407048400)),
   (39169, (true, 14209308, 19, 5283494358), (true, 4704558057627961, 81534, 322189973361010549993445)),
   (39185, (true, 15208834865, 299, 1825181756829900), (true, 217852788266569, 65726, 2024069492201041641603))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert192

#print axioms Rank2Cert192.on_curve
#print axioms Rank2Cert192.indep
#print axioms Rank2Cert192.count
