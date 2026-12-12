/-
  bsd/Rank2Cert1096.lean — T39 cycle 2548 (goal G895): rank ≥ 2 for 2 of the 7 congruent curves in 219801–220000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1096
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (219883, (true, 31444155625, 378, 228406573161325), (true, 119873976853, 171, 41444009897454820)),
   (219945, (true, 2864896, 3, 3505435856), (false, 5251455, 14, 98053587225))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1096

#print axioms Rank2Cert1096.on_curve
#print axioms Rank2Cert1096.indep
#print axioms Rank2Cert1096.count
