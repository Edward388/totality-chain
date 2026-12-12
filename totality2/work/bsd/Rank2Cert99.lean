/-
  bsd/Rank2Cert99.lean — T39 cycle 450 (goal G167): rank ≥ 2 for 5 of the 6 congruent curves in 20401–20600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert99
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (20410, (false, 3600, 1, 1205400), (true, 285610, 3, 116880400)),
   (20474, (true, 4259578, 7, 8543927568), (true, 1790324037378548281, 1563866, 2394569994249938466200812365)),
   (20514, (true, 4869228, 11, 9243682812), (true, 28158, 1, 3236688)),
   (20553, (true, 1221025, 7, 762896420), (false, 13526288, 27, 23702317660)),
   (20586, (true, 33282, 1, 4770936), (true, 127308, 1, 44826012))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert99

#print axioms Rank2Cert99.on_curve
#print axioms Rank2Cert99.indep
#print axioms Rank2Cert99.count
