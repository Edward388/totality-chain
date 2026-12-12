/-
  bsd/Rank2Cert91.lean — T39 cycle 441 (goal G158): rank ≥ 2 for 4 of the 7 congruent curves in 18801–19000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert91
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (18849, (true, 75119548, 13, 650486994542), (true, 237251797225, 3042, 78335345088943955)),
   (18907, (true, 634957, 1, 505735980), (true, 5178961225, 126, 372077415396035)),
   (18921, (true, 70225, 1, 17921420), (true, 67473, 1, 16823268)),
   (18995, (true, 3065445, 11, 3551374800), (true, 7068605, 19, 4561836300))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert91

#print axioms Rank2Cert91.on_curve
#print axioms Rank2Cert91.indep
#print axioms Rank2Cert91.count
