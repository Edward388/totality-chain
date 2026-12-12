/-
  bsd/Rank2Cert765.lean — T39 cycle 1722 (goal G848): rank ≥ 2 for 2 of the 8 congruent curves in 153601–153800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert765
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (153665, (false, 784, 1, 4302564), (true, 40439864385, 92, 8128114369286175)),
   (153745, (false, 7056, 1, 12900972), (true, 59062498855369, 2773, 453816943150213605072))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert765

#print axioms Rank2Cert765.on_curve
#print axioms Rank2Cert765.indep
#print axioms Rank2Cert765.count
