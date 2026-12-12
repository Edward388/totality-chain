/-
  bsd/Rank2Cert255.lean — T39 cycle 623 (goal G336): rank ≥ 2 for 3 of the 7 congruent curves in 51601–51800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert255
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (51610, (true, 71983615210, 387, 19201366656690400), (true, 447487413025, 1936, 269930910046655025)),
   (51649, (true, 3553225, 3, 6640266880), (false, 14400, 1, 5952120)),
   (51779, (true, 316771, 1, 175888440), (true, 7682803859076025, 122404, 669968086377166080554835))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert255

#print axioms Rank2Cert255.on_curve
#print axioms Rank2Cert255.indep
#print axioms Rank2Cert255.count
