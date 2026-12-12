/-
  bsd/Rank2Cert671.lean — T39 cycle 1534 (goal G839): rank ≥ 2 for 4 of the 6 congruent curves in 134801–135000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert671
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (134890, (false, 6544810, 7, 2361956400), (true, 4437881, 2, 9279609171)),
   (134970, (false, 3750, 1, 8262000), (false, 715310670, 169, 101309305167000)),
   (134979, (false, 885573, 7, 6168026124), (true, 623650729, 18, 15536089257715)),
   (134994, (true, 136806, 1, 8208360), (true, 6794698, 7, 4049640008))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert671

#print axioms Rank2Cert671.on_curve
#print axioms Rank2Cert671.indep
#print axioms Rank2Cert671.count
