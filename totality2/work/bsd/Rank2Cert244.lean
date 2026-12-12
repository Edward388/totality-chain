/-
  bsd/Rank2Cert244.lean — T39 cycle 611 (goal G324): rank ≥ 2 for 3 of the 6 congruent curves in 49401–49600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert244
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (49449, (false, 177277775, 156, 15847818546455), (true, 1889273770213729, 75145, 81216912892384678815692)),
   (49465, (true, 35406067225, 843, 796289747047300), (true, 164521905769, 1533, 47222233059888172)),
   (49569, (true, 145119, 1, 51957360), (true, 26223600, 23, 1482944580))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert244

#print axioms Rank2Cert244.on_curve
#print axioms Rank2Cert244.indep
#print axioms Rank2Cert244.count
