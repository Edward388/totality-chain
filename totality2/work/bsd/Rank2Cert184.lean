/-
  bsd/Rank2Cert184.lean — T39 cycle 544 (goal G258): rank ≥ 2 for 3 of the 13 congruent curves in 37401–37600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert184
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (37505, (true, 41485949761, 545, 8139563087129616), (true, 92906176276225, 14272, 892470154432640580225)),
   (37513, (false, 139167, 4, 217806225), (true, 11237823, 11, 34462657200)),
   (37522, (true, 4169833, 6, 8055716075), (false, 716308850, 167, 20417250934080))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert184

#print axioms Rank2Cert184.on_curve
#print axioms Rank2Cert184.indep
#print axioms Rank2Cert184.count
