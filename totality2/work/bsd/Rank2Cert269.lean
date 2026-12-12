/-
  bsd/Rank2Cert269.lean — T39 cycle 638 (goal G351): rank ≥ 2 for 2 of the 7 congruent curves in 54401–54600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert269
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (54417, (true, 89733633, 32, 666272225025), (false, 577915136, 1185, 1836922822008112)),
   (54426, (true, 58482, 1, 5175144), (true, 112908, 1, 33240348))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert269

#print axioms Rank2Cert269.on_curve
#print axioms Rank2Cert269.indep
#print axioms Rank2Cert269.count
