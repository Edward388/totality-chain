/-
  bsd/Rank2Cert376.lean — T39 cycle 876 (goal G589): rank ≥ 2 for 5 of the 9 congruent curves in 75801–76000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert376
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (75835, (true, 79431725, 13, 698655535800), (false, 296982935, 1178, 1813528103556525)),
   (75922, (true, 80964268, 9, 726413135140), (true, 24219118, 9, 115283001680)),
   (75946, (true, 343408, 1, 196257672), (false, 673913087, 216, 90305442650753)),
   (75961, (true, 232965502225, 1561, 68280438273119820), (true, 40113285585025, 8687, 251450215259197428060)),
   (75985, (true, 211185, 1, 90550200), (true, 105264224065, 1161, 7882975697597000))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert376

#print axioms Rank2Cert376.on_curve
#print axioms Rank2Cert376.indep
#print axioms Rank2Cert376.count
