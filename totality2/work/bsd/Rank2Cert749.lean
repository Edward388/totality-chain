/-
  bsd/Rank2Cert749.lean — T39 cycle 1690 (goal G847): rank ≥ 2 for 2 of the 5 congruent curves in 150401–150600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert749
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (150465, (true, 24940085940025, 2438, 124470807617028839525), (false, 193406517311, 1216, 48363669467063713)),
   (150546, (false, 11154, 1, 15855840), (true, 939784830625, 2356, 416852160185349775))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert749

#print axioms Rank2Cert749.on_curve
#print axioms Rank2Cert749.indep
#print axioms Rank2Cert749.count
