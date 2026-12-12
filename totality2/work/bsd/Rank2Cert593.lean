/-
  bsd/Rank2Cert593.lean — T39 cycle 1370 (goal G806): rank ≥ 2 for 2 of the 8 congruent curves in 119201–119400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert593
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (119210, (true, 54057150, 13, 368813915400), (false, 11466350, 13, 56092877400)),
   (119355, (true, 14521525, 7, 50651079200), (true, 46798583220601, 6538, 318238578927289052549))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert593

#print axioms Rank2Cert593.on_curve
#print axioms Rank2Cert593.indep
#print axioms Rank2Cert593.count
