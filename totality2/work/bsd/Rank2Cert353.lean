/-
  bsd/Rank2Cert353.lean — T39 cycle 802 (goal G514): rank ≥ 2 for 4 of the 6 congruent curves in 71201–71400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert353
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (71305, (true, 1203409, 3, 1116763552), (true, 461143198320025, 80409, 219280535420396717800)),
   (71337, (true, 251429824, 35, 3738255099832), (true, 83595225, 29, 532250070660)),
   (71346, (false, 11154, 7, 369214560), (true, 152421, 1, 52585245)),
   (71385, (false, 67335, 1, 6150600), (false, 159135, 2, 94577175))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert353

#print axioms Rank2Cert353.on_curve
#print axioms Rank2Cert353.indep
#print axioms Rank2Cert353.count
