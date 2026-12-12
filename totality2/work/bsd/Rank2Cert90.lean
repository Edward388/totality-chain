/-
  bsd/Rank2Cert90.lean — T39 cycle 440 (goal G157): rank ≥ 2 for 5 of the 7 congruent curves in 18601–18800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert90
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (18618, (true, 1717350, 1, 2250415440), (false, 917957387, 1303, 957304085316965)),
   (18705, (true, 158025, 2, 55331325), (true, 13127169, 26, 12777508953)),
   (18722, (false, 376475, 59, 39986840355), (true, 7065853, 1, 18782152935)),
   (18746, (true, 36386077, 9, 219292796359), (true, 28350, 1, 3580920)),
   (18761, (false, 1199025, 29, 17226951720), (true, 236257273, 57, 3508488006128))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert90

#print axioms Rank2Cert90.on_curve
#print axioms Rank2Cert90.indep
#print axioms Rank2Cert90.count
