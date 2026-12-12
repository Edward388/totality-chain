/-
  bsd/Rank2Cert237.lean — T39 cycle 604 (goal G317): rank ≥ 2 for 2 of the 9 congruent curves in 48001–48200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert237
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (48059, (true, 1167067, 1, 1259723256), (false, 88258203, 47, 554274875616)),
   (48146, (false, 350, 3, 8106560), (true, 8864982, 13, 10477123944))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert237

#print axioms Rank2Cert237.on_curve
#print axioms Rank2Cert237.indep
#print axioms Rank2Cert237.count
