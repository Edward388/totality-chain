/-
  bsd/Rank2Cert571.lean — T39 cycle 1326 (goal G786): rank ≥ 2 for 4 of the 10 congruent curves in 114801–115000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert571
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (114810, (true, 9584410, 9, 7179594400), (true, 1481049, 2, 1713573693)),
   (114835, (true, 116365, 1, 6415800), (true, 11685724435, 67, 1262003290432500)),
   (114915, (false, 95039781, 29, 170927136072), (false, 34204595309, 997, 20156229807176836)),
   (114985, (true, 3129361, 4, 4478115591), (true, 2176785, 1, 3207129900))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert571

#print axioms Rank2Cert571.on_curve
#print axioms Rank2Cert571.indep
#print axioms Rank2Cert571.count
