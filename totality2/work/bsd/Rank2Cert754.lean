/-
  bsd/Rank2Cert754.lean — T39 cycle 1700 (goal G847): rank ≥ 2 for 2 of the 9 congruent curves in 151401–151600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert754
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (151409, (false, 76144250983, 3073, 393984055357021284), (true, 5957798543647729, 178010, 272641499980181102385567)),
   (151554, (true, 9924525, 7, 20741595615), (false, 197614352, 43, 2792949690232))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert754

#print axioms Rank2Cert754.on_curve
#print axioms Rank2Cert754.indep
#print axioms Rank2Cert754.count
