/-
  bsd/Rank2Cert245.lean — T39 cycle 612 (goal G325): rank ≥ 2 for 3 of the 8 congruent curves in 49601–49800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert245
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (49601, (true, 21989627521, 136, 3257980736343615), (false, 519726033, 5609, 35575296127909824)),
   (49714, (false, 19545687, 1702, 636683046041973), (true, 237917, 1, 113486409)),
   (49794, (true, 9945097, 14, 6028787899), (true, 129005243929, 1472, 25401143967484285))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert245

#print axioms Rank2Cert245.on_curve
#print axioms Rank2Cert245.indep
#print axioms Rank2Cert245.count
