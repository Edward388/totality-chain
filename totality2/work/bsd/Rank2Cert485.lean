/-
  bsd/Rank2Cert485.lean — T39 cycle 1130 (goal G750): rank ≥ 2 for 2 of the 8 congruent curves in 97601–97800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert485
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (97665, (false, 75615, 1, 16997400), (true, 76567870681, 549, 19558729680929504)),
   (97674, (true, 32867593, 2, 188417468987), (true, 10701261114, 115, 1098917741271888))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert485

#print axioms Rank2Cert485.on_curve
#print axioms Rank2Cert485.indep
#print axioms Rank2Cert485.count
