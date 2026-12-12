/-
  bsd/Rank2Cert648.lean — T39 cycle 1488 (goal G836): rank ≥ 2 for 4 of the 4 congruent curves in 130201–130400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert648
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (130219, (true, 257399307, 31, 3608729654376), (true, 1467838231390129, 105772, 6867205075157976449175)),
   (130226, (true, 74337196, 15, 589039297244), (false, 1222174, 5, 3335950176)),
   (130305, (true, 133225, 1, 10125100), (true, 66585855, 1, 543340576800)),
   (130385, (false, 5776, 1, 9899532), (true, 1365599318387137201, 444661, 1595539404275731202230236876))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert648

#print axioms Rank2Cert648.on_curve
#print axioms Rank2Cert648.indep
#print axioms Rank2Cert648.count
