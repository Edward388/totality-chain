/-
  bsd/Rank2Cert1076.lean — T39 cycle 2508 (goal G893): rank ≥ 2 for 3 of the 6 congruent curves in 215801–216000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1076
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (215906, (true, 130348713474, 535, 41435870418310368), (true, 83431434025, 508, 17937151296920235)),
   (215930, (true, 2964130, 3, 3853369000), (false, 295806654, 107, 42213671155656)),
   (215969, (true, 33491232439921, 7353, 181657597316088292840), (true, 2621247593930641, 52519, 130691523448395180816480))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert1076

#print axioms Rank2Cert1076.on_curve
#print axioms Rank2Cert1076.indep
#print axioms Rank2Cert1076.count
