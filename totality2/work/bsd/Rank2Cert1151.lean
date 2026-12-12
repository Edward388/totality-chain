/-
  bsd/Rank2Cert1151.lean — T39 cycle 2658 (goal G901): rank ≥ 2 for 4 of the 12 congruent curves in 230801–231000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1151
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (230874, (false, 5082, 1, 16454592), (true, 459358, 1, 269154152)),
   (230906, (false, 172055572, 1169, 4139029737583572), (false, 1050278723, 583, 2543230477977111)),
   (230945, (true, 65105920, 13, 420467256000), (true, 131626495, 3, 1509943935500)),
   (230979, (true, 1266993, 2, 975876993), (true, 7534821, 1, 20673083340))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert1151

#print axioms Rank2Cert1151.on_curve
#print axioms Rank2Cert1151.indep
#print axioms Rank2Cert1151.count
