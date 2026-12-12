/-
  bsd/Rank2Cert846.lean — T39 cycle 2030 (goal G870): rank ≥ 2 for 3 of the 7 congruent curves in 169801–170000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert846
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (169898, (true, 4369833, 2, 9023618955), (true, 424948746061225, 2236, 8759997060576732327915)),
   (169905, (true, 19850929, 8, 73994787433), (true, 65100969705, 149, 16582535830648800)),
   (169945, (true, 54128241, 16, 236931370761), (false, 6959504, 573, 147199649723756))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert846

#print axioms Rank2Cert846.on_curve
#print axioms Rank2Cert846.indep
#print axioms Rank2Cert846.count
