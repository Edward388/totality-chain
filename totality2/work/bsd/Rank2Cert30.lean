/-
  bsd/Rank2Cert30.lean — T39 cycle 369 (goal G91): rank ≥ 2 for 9 of the 12 congruent curves in 6601–6800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert30
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (6641, (true, 5498667409, 693, 332148284350660), (true, 10952250409, 1207, 537181280815380)),
   (6649, (true, 2325625, 18, 1336118075), (true, 490455105625, 8526, 58320041571552725)),
   (6657, (true, 6397552, 31, 119686420), (false, 804447, 11, 36876420)),
   (6674, (true, 6216338, 7, 15477475728), (true, 34117488, 53, 166499027688)),
   (6681, (true, 23630697, 52, 74050727499), (false, 19209473, 227, 1506516093784)),
   (6690, (true, 14620326, 43, 29800401624), (true, 497290, 3, 348103000)),
   (6706, (true, 7406, 1, 270480), (true, 10303799177, 806, 947830962998661)),
   (6745, (true, 102524, 1, 32756418), (true, 198474705025, 5258, 30277570917814425)),
   (6771, (true, 11163, 1, 937692), (true, 295867459969, 856, 160910630236966465))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 9 := rfl

end Rank2Cert30

#print axioms Rank2Cert30.on_curve
#print axioms Rank2Cert30.indep
#print axioms Rank2Cert30.count
