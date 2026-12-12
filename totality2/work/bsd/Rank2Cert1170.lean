/-
  bsd/Rank2Cert1170.lean — T39 cycle 2708 (goal G903): rank ≥ 2 for 1 of the 2 congruent curves in 234601–234800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1170
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (234681, (true, 1805621479686025, 85897, 21751022381376522017440), (false, 917590928, 83, 40321080157996))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 1 := rfl

end Rank2Cert1170

#print axioms Rank2Cert1170.on_curve
#print axioms Rank2Cert1170.indep
#print axioms Rank2Cert1170.count
