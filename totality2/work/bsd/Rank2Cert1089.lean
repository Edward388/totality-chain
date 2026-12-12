/-
  bsd/Rank2Cert1089.lean — T39 cycle 2534 (goal G895): rank ≥ 2 for 2 of the 5 congruent curves in 218401–218600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1089
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (218545, (false, 276248900, 87, 27107374297150), (false, 1228062500, 79, 20796996333750)),
   (218569, (true, 31982236, 9, 150629062870), (true, 286549423225, 317, 152939541654220620))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1089

#print axioms Rank2Cert1089.on_curve
#print axioms Rank2Cert1089.indep
#print axioms Rank2Cert1089.count
