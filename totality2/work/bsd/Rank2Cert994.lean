/-
  bsd/Rank2Cert994.lean — T39 cycle 2344 (goal G885): rank ≥ 2 for 3 of the 10 congruent curves in 199401–199600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert994
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (199545, (true, 40068636, 13, 136974632166), (true, 19327427312209, 4935, 82239212299526713052)),
   (199563, (true, 62082657, 8, 478701630225), (true, 804828297, 62, 6906980664675)),
   (199595, (true, 1987164, 1, 2787075438), (true, 7986103225, 62, 710376896535525))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert994

#print axioms Rank2Cert994.on_curve
#print axioms Rank2Cert994.indep
#print axioms Rank2Cert994.count
