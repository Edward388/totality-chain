/-
  bsd/Rank2Cert998.lean — T39 cycle 2352 (goal G886): rank ≥ 2 for 3 of the 7 congruent curves in 200201–200400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert998
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (200298, (true, 3591057, 4, 3070353735), (true, 80172666, 5, 716457991536)),
   (200305, (true, 278138095, 31, 3348278520600), (true, 448611946225, 27, 300473536484871100)),
   (200362, (true, 1667138, 1, 2136967800), (false, 164346327, 602, 930866131893195))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert998

#print axioms Rank2Cert998.on_curve
#print axioms Rank2Cert998.indep
#print axioms Rank2Cert998.count
