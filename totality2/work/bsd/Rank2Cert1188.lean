/-
  bsd/Rank2Cert1188.lean — T39 cycle 2744 (goal G905): rank ≥ 2 for 3 of the 4 congruent curves in 238201–238400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1188
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (238210, (false, 11642410, 7, 2847912600), (true, 13673254, 3, 49934723608)),
   (238355, (true, 87917180, 7, 817041679350), (false, 35465495, 16, 295702996875)),
   (238386, (false, 1176863442, 137, 148086932064192), (false, 1268338944, 73, 2550376150560))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert1188

#print axioms Rank2Cert1188.on_curve
#print axioms Rank2Cert1188.indep
#print axioms Rank2Cert1188.count
