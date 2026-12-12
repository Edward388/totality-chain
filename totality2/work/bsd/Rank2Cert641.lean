/-
  bsd/Rank2Cert641.lean — T39 cycle 1474 (goal G835): rank ≥ 2 for 3 of the 11 congruent curves in 128801–129000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert641
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (128841, (false, 38913600, 37, 1073181459240), (true, 146103715751569, 33197, 416213946488040422680)),
   (128874, (true, 2506188, 1, 3962283228), (false, 6125087, 8, 13670668207)),
   (128945, (true, 485809, 1, 326463648), (true, 34768771215025, 783, 205013703366839441800))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert641

#print axioms Rank2Cert641.on_curve
#print axioms Rank2Cert641.indep
#print axioms Rank2Cert641.count
