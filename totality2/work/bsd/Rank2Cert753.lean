/-
  bsd/Rank2Cert753.lean — T39 cycle 1698 (goal G847): rank ≥ 2 for 3 of the 5 congruent curves in 151201–151400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert753
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (151242, (false, 85683, 1, 36481185), (true, 2217397, 3, 2606568965)),
   (151257, (true, 80065372, 23, 25420755610), (true, 10555023700146025, 28842, 1084321225097443439732845)),
   (151305, (true, 172480, 1, 34388200), (true, 35688345, 2, 213170524875))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert753

#print axioms Rank2Cert753.on_curve
#print axioms Rank2Cert753.indep
#print axioms Rank2Cert753.count
