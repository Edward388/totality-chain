/-
  bsd/Rank2Cert961.lean — T39 cycle 2278 (goal G882): rank ≥ 2 for 4 of the 8 congruent curves in 192801–193000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert961
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (192881, (true, 244115015625, 724, 109781639170090875), (true, 28243410689209, 10269, 104139488342907226000)),
   (192946, (true, 1820482, 3, 737380736), (false, 224057538, 101, 29270218552944)),
   (192955, (true, 58950509, 1, 452615072748), (true, 2854927250271082009, 205870, 4823816594094788773820900277)),
   (192985, (true, 116020979573175625, 624396, 30082499171762307999581125), (true, 29807989696509025, 190959, 5000869904214712283361100))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert961

#print axioms Rank2Cert961.on_curve
#print axioms Rank2Cert961.indep
#print axioms Rank2Cert961.count
