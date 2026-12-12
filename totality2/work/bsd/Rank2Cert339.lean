/-
  bsd/Rank2Cert339.lean — T39 cycle 758 (goal G471): rank ≥ 2 for 4 of the 14 congruent curves in 68401–68600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert339
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (68401, (false, 686857, 11, 6835657512), (true, 48179727152418481, 692609, 7743764210378018679748080)),
   (68482, (true, 249218, 1, 119624640), (true, 13351177, 6, 47945300165)),
   (68561, (false, 67600, 1, 2974140), (true, 13167780296400601, 189805, 1484194579813884296302776)),
   (68586, (true, 112000938, 17, 1166601770208), (true, 231886, 1, 106667560))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert339

#print axioms Rank2Cert339.on_curve
#print axioms Rank2Cert339.indep
#print axioms Rank2Cert339.count
