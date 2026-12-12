/-
  bsd/Rank2Cert491.lean — T39 cycle 1144 (goal G756): rank ≥ 2 for 2 of the 6 congruent curves in 98801–99000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert491
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (98810, (true, 19850929, 4, 88163647383), (false, 9640000, 71, 1546232382000)),
   (98826, (false, 28224, 1, 15911280), (true, 99372, 1, 3279276))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert491

#print axioms Rank2Cert491.on_curve
#print axioms Rank2Cert491.indep
#print axioms Rank2Cert491.count
