/-
  bsd/Rank2Cert796.lean — T39 cycle 1906 (goal G856): rank ≥ 2 for 2 of the 6 congruent curves in 159801–160000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert796
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (159803, (true, 14085493, 9, 20846529640), (true, 438298285681, 550, 288401193915871329)),
   (159915, (false, 2558535, 4, 37077075), (false, 38829, 1, 30568356))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert796

#print axioms Rank2Cert796.on_curve
#print axioms Rank2Cert796.indep
#print axioms Rank2Cert796.count
