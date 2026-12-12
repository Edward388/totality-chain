/-
  bsd/Rank2Cert364.lean — T39 cycle 838 (goal G548): rank ≥ 2 for 3 of the 8 congruent curves in 73401–73600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert364
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (73474, (false, 51842, 1, 11854752), (true, 366338719560529, 9164, 7010720023926537584295)),
   (73554, (false, 8303, 4, 107234119), (true, 75504, 1, 4684680)),
   (73595, (true, 83205, 1, 11197200), (true, 4192045, 1, 8581673100))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert364

#print axioms Rank2Cert364.on_curve
#print axioms Rank2Cert364.indep
#print axioms Rank2Cert364.count
