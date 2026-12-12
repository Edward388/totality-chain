/-
  bsd/Rank2Cert451.lean — T39 cycle 1056 (goal G702): rank ≥ 2 for 2 of the 4 congruent curves in 90801–91000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert451
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (90865, (true, 167209855831225, 42798, 207969362376128677925), (true, 93161123304001, 28362, 557526711443967145799)),
   (90915, (true, 50094165, 23, 99186446700), (true, 57605625, 2, 437208589125))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert451

#print axioms Rank2Cert451.on_curve
#print axioms Rank2Cert451.indep
#print axioms Rank2Cert451.count
