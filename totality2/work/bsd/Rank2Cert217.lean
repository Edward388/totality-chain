/-
  bsd/Rank2Cert217.lean — T39 cycle 581 (goal G295): rank ≥ 2 for 2 of the 3 congruent curves in 44001–44200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert217
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (44115, (true, 748225, 4, 214740575), (false, 8100, 1, 3902850)),
   (44187, (false, 11892243, 19, 36662274000), (true, 54615132, 31, 253823825970))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert217

#print axioms Rank2Cert217.on_curve
#print axioms Rank2Cert217.indep
#print axioms Rank2Cert217.count
