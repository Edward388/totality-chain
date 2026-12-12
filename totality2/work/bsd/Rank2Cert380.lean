/-
  bsd/Rank2Cert380.lean — T39 cycle 886 (goal G596): rank ≥ 2 for 2 of the 9 congruent curves in 76601–76800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert380
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (76713, (true, 117975, 1, 30785040), (true, 3955052105532025, 94713, 244936101790864871438680)),
   (76755, (true, 151725, 1, 50979600), (false, 68192831, 36, 598051217953))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert380

#print axioms Rank2Cert380.on_curve
#print axioms Rank2Cert380.indep
#print axioms Rank2Cert380.count
