/-
  bsd/Rank2Cert756.lean — T39 cycle 1704 (goal G847): rank ≥ 2 for 2 of the 5 congruent curves in 151801–152000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert756
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (151810, (true, 20313964, 9, 72877269212), (true, 187765, 1, 47880075)),
   (151970, (true, 1478750, 1, 1788696000), (true, 692770, 1, 562567200))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert756

#print axioms Rank2Cert756.on_curve
#print axioms Rank2Cert756.indep
#print axioms Rank2Cert756.count
