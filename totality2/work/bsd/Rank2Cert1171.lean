/-
  bsd/Rank2Cert1171.lean — T39 cycle 2710 (goal G903): rank ≥ 2 for 2 of the 4 congruent curves in 234801–235000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1171
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (234865, (true, 575539975, 39, 10825851637700), (true, 12794366395474225, 74373, 1439719073317108830360700)),
   (234915, (false, 22500, 1, 35075250), (true, 530160, 1, 346056300))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1171

#print axioms Rank2Cert1171.on_curve
#print axioms Rank2Cert1171.indep
#print axioms Rank2Cert1171.count
