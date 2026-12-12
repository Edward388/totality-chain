/-
  bsd/Rank2Cert125.lean — T39 cycle 477 (goal G194): rank ≥ 2 for 6 of the 11 congruent curves in 25601–25800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert125
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (25619, (true, 509777, 4, 216387801), (true, 4458774319561, 2884, 9404305526047715205)),
   (25681, (true, 217985338321, 1253, 100018863396314820), (true, 1275514153064281, 2543, 45554147026731150249780)),
   (25690, (false, 18490, 1, 2425200), (true, 458654, 1, 310131192)),
   (25707, (true, 583737, 4, 316468845), (true, 5800377, 8, 13395870675)),
   (25745, (true, 62792055, 49, 87490263300), (true, 236698225, 38, 3596406600225)),
   (25795, (true, 9898245, 19, 10558128000), (true, 29149120, 1, 157375818600))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert125

#print axioms Rank2Cert125.on_curve
#print axioms Rank2Cert125.indep
#print axioms Rank2Cert125.count
