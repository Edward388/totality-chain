/-
  bsd/Rank2Cert280.lean — T39 cycle 650 (goal G362): rank ≥ 2 for 5 of the 7 congruent curves in 56601–56800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert280
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (56715, (false, 15, 2, 878625), (true, 18810475, 17, 40028690800)),
   (56721, (true, 28984431, 17, 128690873640), (true, 103929509161, 154, 33502092435464435)),
   (56730, (true, 167445, 1, 64466325), (true, 58621, 1, 3575881)),
   (56769, (true, 733552, 1, 626385844), (true, 67293029281, 693, 15959592840264940)),
   (56785, (true, 124025, 1, 38831100), (true, 267787315009707025, 268836, 138558761480874939906112775))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert280

#print axioms Rank2Cert280.on_curve
#print axioms Rank2Cert280.indep
#print axioms Rank2Cert280.count
