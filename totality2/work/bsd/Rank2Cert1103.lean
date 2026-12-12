/-
  bsd/Rank2Cert1103.lean — T39 cycle 2562 (goal G896): rank ≥ 2 for 1 of the 5 congruent curves in 221201–221400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1103
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (221331, (false, 2090000, 9, 25741213300), (false, 62699577600, 1153, 71985028222506960))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 1 := rfl

end Rank2Cert1103

#print axioms Rank2Cert1103.on_curve
#print axioms Rank2Cert1103.indep
#print axioms Rank2Cert1103.count
