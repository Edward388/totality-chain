/-
  bsd/Rank2Cert203.lean — T39 cycle 565 (goal G279): rank ≥ 2 for 5 of the 7 congruent curves in 41201–41400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert203
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (41210, (false, 6400, 1, 3256800), (true, 1515127119025, 3112, 1799113810611506025)),
   (41314, (false, 42350, 3, 76020560), (true, 45508554, 19, 290045999880)),
   (41354, (false, 7187063, 54, 322706752901), (true, 3372149, 5, 5894209893)),
   (41361, (false, 1862537, 11, 6339513248), (false, 1873808, 7, 1057059116)),
   (41385, (true, 180625, 1, 74723500), (true, 173196225, 64, 467572075425))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert203

#print axioms Rank2Cert203.on_curve
#print axioms Rank2Cert203.indep
#print axioms Rank2Cert203.count
