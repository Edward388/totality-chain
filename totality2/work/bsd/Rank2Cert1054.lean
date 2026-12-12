/-
  bsd/Rank2Cert1054.lean — T39 cycle 2464 (goal G891): rank ≥ 2 for 3 of the 9 congruent curves in 211401–211600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1054
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (211497, (true, 3042303, 1, 5293607220), (false, 1107624375, 1192, 10001151922486725)),
   (211530, (false, 6875, 1, 17529875), (true, 225280, 1, 36784000)),
   (211562, (true, 406250, 1, 221052000), (true, 113002864, 5, 1199935650888))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert1054

#print axioms Rank2Cert1054.on_curve
#print axioms Rank2Cert1054.indep
#print axioms Rank2Cert1054.count
