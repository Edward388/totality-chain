/-
  bsd/Rank2Cert780.lean — T39 cycle 1792 (goal G855): rank ≥ 2 for 2 of the 7 congruent curves in 156601–156800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert780
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (156689, (true, 1473715321, 95, 15925952897244), (true, 179431005858156618241, 9169760, 2397023595638188601093986323711)),
   (156769, (true, 148850047, 29, 842962047564), (true, 19094620969, 126, 2616047603381645))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert780

#print axioms Rank2Cert780.on_curve
#print axioms Rank2Cert780.indep
#print axioms Rank2Cert780.count
