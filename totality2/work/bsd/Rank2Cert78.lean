/-
  bsd/Rank2Cert78.lean — T39 cycle 426 (goal G141): rank ≥ 2 for 3 of the 7 congruent curves in 16201–16400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert78
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (16226, (false, 42350, 3, 28761040), (true, 505141, 3, 343690165)),
   (16347, (true, 18871636129, 440, 2555758980779633), (true, 37045883960089, 40700, 153875531074620274813)),
   (16385, (false, 256, 1, 262128), (true, 2604198745009, 4167, 4177378697988551552))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert78

#print axioms Rank2Cert78.on_curve
#print axioms Rank2Cert78.indep
#print axioms Rank2Cert78.count
