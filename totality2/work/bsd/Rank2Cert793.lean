/-
  bsd/Rank2Cert793.lean — T39 cycle 1900 (goal G856): rank ≥ 2 for 2 of the 7 congruent curves in 159201–159400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert793
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (159315, (true, 1164225, 2, 1051295175), (false, 6871823765, 233, 435377242875700)),
   (159321, (true, 535623376118976601, 606309, 389652370522978735452995020), (false, 291984287, 116, 36291327963247))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert793

#print axioms Rank2Cert793.on_curve
#print axioms Rank2Cert793.indep
#print axioms Rank2Cert793.count
