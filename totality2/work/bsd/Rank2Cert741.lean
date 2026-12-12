/-
  bsd/Rank2Cert741.lean — T39 cycle 1674 (goal G846): rank ≥ 2 for 3 of the 12 congruent curves in 148801–149000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert741
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (148890, (false, 600635, 3, 928347875), (false, 165969810, 1349, 3490630637459400)),
   (148915, (true, 689585, 2, 288521025), (true, 977500225, 28, 30342779577825)),
   (148971, (true, 1906887381, 31, 83034807055200), (true, 1473306172, 49, 54859068765514))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert741

#print axioms Rank2Cert741.on_curve
#print axioms Rank2Cert741.indep
#print axioms Rank2Cert741.count
