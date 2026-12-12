/-
  bsd/Rank2Cert1104.lean — T39 cycle 2564 (goal G896): rank ≥ 2 for 2 of the 6 congruent curves in 221401–221600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1104
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (221465, (false, 207025, 1, 35790300), (true, 531098425225, 1443, 191999598746029300)),
   (221482, (true, 93360321, 20, 284581870881), (true, 8807850, 1, 26131691040))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1104

#print axioms Rank2Cert1104.on_curve
#print axioms Rank2Cert1104.indep
#print axioms Rank2Cert1104.count
