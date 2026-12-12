/-
  bsd/Rank2Cert159.lean — T39 cycle 514 (goal G230): rank ≥ 2 for 4 of the 7 congruent curves in 32401–32600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert159
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (32402, (true, 61823033, 2, 486098752845), (true, 41650, 1, 5340720)),
   (32466, (true, 825846, 5, 138555144), (false, 336350, 19, 6794426240)),
   (32505, (true, 293095, 3, 9716300), (true, 34151920, 3, 199575282500)),
   (32595, (true, 1069116, 1, 1104931386), (true, 132703561225, 1638, 36359337991933475))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert159

#print axioms Rank2Cert159.on_curve
#print axioms Rank2Cert159.indep
#print axioms Rank2Cert159.count
