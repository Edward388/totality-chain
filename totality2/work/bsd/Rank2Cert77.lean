/-
  bsd/Rank2Cert77.lean — T39 cycle 425 (goal G140): rank ≥ 2 for 4 of the 11 congruent curves in 16001–16200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert77
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (16089, (true, 748225, 1, 647064980), (true, 927799, 5, 805329532)),
   (16107, (true, 24843, 1, 2981160), (false, 48073077, 269, 8074217518380)),
   (16154, (true, 1116225, 8, 444616095), (true, 1441644469225, 1732, 1729982717243027445)),
   (16185, (true, 21025, 1, 1945900), (true, 4298736, 7, 8759749284))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert77

#print axioms Rank2Cert77.on_curve
#print axioms Rank2Cert77.indep
#print axioms Rank2Cert77.count
