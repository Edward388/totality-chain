/-
  bsd/Rank2Cert440.lean — T39 cycle 1030 (goal G681): rank ≥ 2 for 3 of the 11 congruent curves in 88601–88800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert440
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (88689, (true, 180625, 1, 66874600), (true, 579087, 1, 435473424)),
   (88770, (true, 1809025, 4, 1506917825), (true, 89100, 1, 2286900)),
   (88795, (true, 453005, 1, 298983300), (false, 11681509, 3935, 4699238192880336))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert440

#print axioms Rank2Cert440.on_curve
#print axioms Rank2Cert440.indep
#print axioms Rank2Cert440.count
