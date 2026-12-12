/-
  bsd/Rank2Cert37.lean — T39 cycle 377 (goal G98): rank ≥ 2 for 5 of the 9 congruent curves in 8001–8200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert37
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (8106, (true, 37249, 2, 3538655), (true, 22218, 1, 3083472)),
   (8162, (false, 6727, 2, 2620275), (true, 10011276, 35, 1602916524)),
   (8169, (true, 151321, 3, 51449140), (false, 9241407, 121, 362500294212)),
   (8170, (true, 9245, 1, 416025), (true, 74337196, 5, 640925607756)),
   (8194, (false, 256, 1, 131040), (true, 12791682, 31, 36054071424))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert37

#print axioms Rank2Cert37.on_curve
#print axioms Rank2Cert37.indep
#print axioms Rank2Cert37.count
