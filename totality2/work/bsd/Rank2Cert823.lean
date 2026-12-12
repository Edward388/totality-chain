/-
  bsd/Rank2Cert823.lean — T39 cycle 1968 (goal G859): rank ≥ 2 for 2 of the 7 congruent curves in 165201–165400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert823
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (165315, (true, 412064169, 38, 6818051200653), (false, 246259054109, 2191, 374375288353777136)),
   (165394, (false, 656, 1, 4236120), (true, 104937771481, 320, 33547990724809629))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert823

#print axioms Rank2Cert823.on_curve
#print axioms Rank2Cert823.indep
#print axioms Rank2Cert823.count
