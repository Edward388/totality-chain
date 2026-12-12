/-
  bsd/Rank2Cert58.lean — T39 cycle 399 (goal G119): rank ≥ 2 for 5 of the 9 congruent curves in 12201–12400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert58
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (12257, (false, 9707647, 52, 98734833345), (false, 126221247, 161, 3275681943960)),
   (12306, (true, 2999094, 5, 5166399672), (false, 8750, 9, 93237200)),
   (12331, (true, 344619, 1, 202176480), (true, 278179, 3, 134537480)),
   (12361, (false, 158604743, 119, 932707784184), (true, 77810041, 41, 661436333880)),
   (12369, (true, 13552, 1, 644644), (true, 2193436, 9, 2889851930))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert58

#print axioms Rank2Cert58.on_curve
#print axioms Rank2Cert58.indep
#print axioms Rank2Cert58.count
