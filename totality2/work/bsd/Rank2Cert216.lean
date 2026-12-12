/-
  bsd/Rank2Cert216.lean — T39 cycle 580 (goal G294): rank ≥ 2 for 4 of the 10 congruent curves in 43801–44000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert216
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (43882, (true, 7393420225, 236, 599983546657185), (true, 713435850, 71, 18116879225760)),
   (43890, (true, 45486, 1, 2547216), (true, 450604, 3, 145545092)),
   (43945, (true, 2289169, 3, 3411427672), (true, 52855, 1, 6751800)),
   (43955, (true, 180625, 2, 17588625), (true, 5439245, 11, 2657459700))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert216

#print axioms Rank2Cert216.on_curve
#print axioms Rank2Cert216.indep
#print axioms Rank2Cert216.count
