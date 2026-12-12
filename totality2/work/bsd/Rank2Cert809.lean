/-
  bsd/Rank2Cert809.lean — T39 cycle 1940 (goal G858): rank ≥ 2 for 2 of the 6 congruent curves in 162401–162600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert809
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (162401, (false, 159201, 1, 12799920), (true, 7845601, 1, 21970819920)),
   (162433, (false, 39685087, 17, 157962264720), (true, 7448553025, 31, 642706187565120))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert809

#print axioms Rank2Cert809.on_curve
#print axioms Rank2Cert809.indep
#print axioms Rank2Cert809.count
