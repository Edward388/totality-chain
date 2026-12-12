/-
  bsd/Rank2Cert398.lean — T39 cycle 931 (goal G621): rank ≥ 2 for 2 of the 7 congruent curves in 80201–80400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert398
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (80234, (true, 629442, 1, 495309144), (true, 1441484, 1, 1727988900)),
   (80290, (true, 823690, 3, 358807400), (true, 1777850, 1, 2368096200))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert398

#print axioms Rank2Cert398.on_curve
#print axioms Rank2Cert398.indep
#print axioms Rank2Cert398.count
