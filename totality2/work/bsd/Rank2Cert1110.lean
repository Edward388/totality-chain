/-
  bsd/Rank2Cert1110.lean — T39 cycle 2576 (goal G897): rank ≥ 2 for 2 of the 8 congruent curves in 222601–222800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1110
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (222666, (true, 1670998, 1, 2140787152), (true, 7763118, 1, 21620989368)),
   (222729, (true, 120669159, 23, 286164955440), (true, 328508946649, 834, 166035351439831445))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1110

#print axioms Rank2Cert1110.on_curve
#print axioms Rank2Cert1110.indep
#print axioms Rank2Cert1110.count
