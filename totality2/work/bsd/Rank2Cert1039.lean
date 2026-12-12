/-
  bsd/Rank2Cert1039.lean — T39 cycle 2434 (goal G890): rank ≥ 2 for 2 of the 3 congruent curves in 208401–208600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1039
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (208505, (true, 254320, 1, 73434900), (true, 359487782329, 927, 186859118630474992)),
   (208514, (false, 166464, 1, 51232560), (false, 1201216, 5, 5559527952))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1039

#print axioms Rank2Cert1039.on_curve
#print axioms Rank2Cert1039.indep
#print axioms Rank2Cert1039.count
