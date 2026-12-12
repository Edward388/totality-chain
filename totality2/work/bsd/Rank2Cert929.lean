/-
  bsd/Rank2Cert929.lean — T39 cycle 2208 (goal G879): rank ≥ 2 for 2 of the 5 congruent curves in 186401–186600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert929
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (186465, (true, 86706225, 8, 799691513175), (true, 313445248228225, 1803, 5549344974165212123300)),
   (186594, (false, 1839362, 17, 73093092688), (false, 439943168, 51, 4298364066304))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert929

#print axioms Rank2Cert929.on_curve
#print axioms Rank2Cert929.indep
#print axioms Rank2Cert929.count
