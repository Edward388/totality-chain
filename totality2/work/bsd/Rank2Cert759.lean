/-
  bsd/Rank2Cert759.lean — T39 cycle 1710 (goal G848): rank ≥ 2 for 2 of the 6 congruent curves in 152401–152600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert759
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (152418, (false, 1834602, 17, 59611222440), (false, 157960334, 75, 10590919959536)),
   (152481, (true, 153328, 1, 6301988), (true, 326164503000625, 17433, 5830783277896069137800))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert759

#print axioms Rank2Cert759.on_curve
#print axioms Rank2Cert759.indep
#print axioms Rank2Cert759.count
