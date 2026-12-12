/-
  bsd/Rank2Cert1022.lean — T39 cycle 2400 (goal G888): rank ≥ 2 for 2 of the 5 congruent curves in 205001–205200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1022
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (205010, (true, 1303210, 1, 1469197800), (false, 237052150, 167, 87954151525800)),
   (205145, (true, 1221025, 2, 999124425), (true, 1177025, 2, 915469575))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1022

#print axioms Rank2Cert1022.on_curve
#print axioms Rank2Cert1022.indep
#print axioms Rank2Cert1022.count
