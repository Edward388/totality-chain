/-
  bsd/Rank2Cert487.lean — T39 cycle 1136 (goal G752): rank ≥ 2 for 3 of the 12 congruent curves in 98001–98200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert487
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (98106, (true, 214533, 1, 88368093), (false, 452896302, 383, 306109871194248)),
   (98161, (true, 4021948, 3, 7868941262), (true, 8519936345449, 4146, 24376210917613249645)),
   (98169, (true, 74706609, 20, 549317695977), (true, 1853488922041, 2783, 2301307593527634400))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert487

#print axioms Rank2Cert487.on_curve
#print axioms Rank2Cert487.indep
#print axioms Rank2Cert487.count
