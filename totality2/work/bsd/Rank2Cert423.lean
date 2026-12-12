/-
  bsd/Rank2Cert423.lean — T39 cycle 994 (goal G653): rank ≥ 2 for 3 of the 7 congruent curves in 85201–85400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert423
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (85210, (true, 3260410, 1, 5885182800), (true, 955046819634570961, 2188734, 843784675171066566435578759)),
   (85314, (true, 3187225, 2, 5657379805), (true, 613110025, 6, 15181062802235)),
   (85386, (true, 1282288, 3, 1162394072), (true, 1390572, 1, 1636703244))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert423

#print axioms Rank2Cert423.on_curve
#print axioms Rank2Cert423.indep
#print axioms Rank2Cert423.count
