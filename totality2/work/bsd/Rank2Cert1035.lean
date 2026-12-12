/-
  bsd/Rank2Cert1035.lean — T39 cycle 2426 (goal G889): rank ≥ 2 for 3 of the 8 congruent curves in 207601–207800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1035
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (207610, (false, 14400, 1, 24853200), (true, 3792707914051225, 108808, 177885716167131527492925)),
   (207690, (true, 360150, 1, 176576400), (true, 10236150, 7, 3521235600)),
   (207746, (true, 221804, 1, 36597660), (true, 11265100, 3, 37285227980))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert1035

#print axioms Rank2Cert1035.on_curve
#print axioms Rank2Cert1035.indep
#print axioms Rank2Cert1035.count
