/-
  bsd/Rank2Cert489.lean — T39 cycle 1140 (goal G754): rank ≥ 2 for 3 of the 6 congruent curves in 98401–98600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert489
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (98410, (true, 894010, 3, 115055200), (true, 452259811492801, 8334, 9616840024605232118401)),
   (98427, (true, 28954762725, 241, 4829986625466240), (true, 329982521547, 1781, 61375202721540540)),
   (98571, (true, 789525, 1, 696045240), (true, 23533852, 1, 114165719326))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert489

#print axioms Rank2Cert489.on_curve
#print axioms Rank2Cert489.indep
#print axioms Rank2Cert489.count
