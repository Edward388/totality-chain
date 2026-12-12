/-
  bsd/Rank2Cert333.lean — T39 cycle 739 (goal G452): rank ≥ 2 for 3 of the 10 congruent curves in 67201–67400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert333
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (67210, (true, 1922206, 3, 2529623096), (false, 253109610, 383, 156798748033200)),
   (67235, (true, 428485, 1, 277006500), (true, 150299659225, 1026, 51403947006531925)),
   (67355, (true, 14357072041, 282, 1596073065252211), (true, 1927633658280625, 22852, 84618327799619294363625))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert333

#print axioms Rank2Cert333.on_curve
#print axioms Rank2Cert333.indep
#print axioms Rank2Cert333.count
