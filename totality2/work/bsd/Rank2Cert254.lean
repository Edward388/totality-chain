/-
  bsd/Rank2Cert254.lean — T39 cycle 622 (goal G335): rank ≥ 2 for 2 of the 6 congruent curves in 51401–51600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert254
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (51569, (true, 18503008769, 374, 2317753445990745), (true, 34374592, 9, 200044194616)),
   (51585, (false, 4335, 2, 13582575), (true, 4453656316, 229, 236107877480414))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert254

#print axioms Rank2Cert254.on_curve
#print axioms Rank2Cert254.indep
#print axioms Rank2Cert254.count
