/-
  bsd/Rank2Cert355.lean — T39 cycle 808 (goal G520): rank ≥ 2 for 2 of the 4 congruent curves in 71601–71800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert355
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (71610, (true, 80850, 1, 10672200), (true, 562650, 1, 418611600)),
   (71689, (true, 80937, 1, 10688376), (true, 29243395981456697569, 13483061, 141567440234963505099837703560))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert355

#print axioms Rank2Cert355.on_curve
#print axioms Rank2Cert355.indep
#print axioms Rank2Cert355.count
