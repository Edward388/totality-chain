/-
  bsd/Rank2Cert948.lean — T39 cycle 2252 (goal G881): rank ≥ 2 for 3 of the 4 congruent curves in 190201–190400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert948
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (190210, (false, 6839290, 139, 9610980665400), (false, 566766, 11, 17321635248)),
   (190211, (true, 482589, 1, 308108760), (true, 91230133931860225, 77158, 27553324701554851820168295)),
   (190385, (true, 255025, 1, 85688400), (true, 663065, 1, 517190700))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert948

#print axioms Rank2Cert948.on_curve
#print axioms Rank2Cert948.indep
#print axioms Rank2Cert948.count
