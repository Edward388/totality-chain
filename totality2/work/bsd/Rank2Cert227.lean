/-
  bsd/Rank2Cert227.lean — T39 cycle 592 (goal G306): rank ≥ 2 for 4 of the 12 congruent curves in 46001–46200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert227
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (46002, (false, 17424, 5, 151789176), (true, 80850, 1, 18905040)),
   (46065, (true, 2512225, 3, 3927281300), (true, 11470185, 11, 33951747600)),
   (46081, (true, 909476932225, 3926, 541717907597569305), (false, 27638073783, 3761, 108265900853149836)),
   (46169, (true, 2279817, 7, 426131376), (true, 1473548640675241, 173383, 19001752000011143237160))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert227

#print axioms Rank2Cert227.on_curve
#print axioms Rank2Cert227.indep
#print axioms Rank2Cert227.count
