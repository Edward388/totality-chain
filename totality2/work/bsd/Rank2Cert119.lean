/-
  bsd/Rank2Cert119.lean — T39 cycle 470 (goal G187): rank ≥ 2 for 4 of the 10 congruent curves in 24401–24600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert119
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (24409, (true, 100489, 2, 7536675), (false, 3906063, 184, 1633241489481)),
   (24490, (true, 204490, 1, 91806000), (true, 17905600, 27, 5791754800)),
   (24521, (true, 29929, 1, 2968680), (true, 37975, 1, 5650680)),
   (24530, (true, 19692684, 19, 78055235148), (true, 919145920, 89, 27236382373200))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert119

#print axioms Rank2Cert119.on_curve
#print axioms Rank2Cert119.indep
#print axioms Rank2Cert119.count
