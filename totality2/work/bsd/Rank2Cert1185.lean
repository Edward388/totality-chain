/-
  bsd/Rank2Cert1185.lean — T39 cycle 2738 (goal G904): rank ≥ 2 for 3 of the 6 congruent curves in 237601–237800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1185
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (237666, (true, 4342330668, 77, 270658525298148), (true, 41724880626, 67, 8520216640547040)),
   (237705, (false, 171396, 1, 68187042), (true, 52569375, 1, 381148996500)),
   (237770, (false, 4426955, 19, 180359254725), (true, 10426480, 3, 32950449800))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert1185

#print axioms Rank2Cert1185.on_curve
#print axioms Rank2Cert1185.indep
#print axioms Rank2Cert1185.count
