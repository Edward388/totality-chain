/-
  bsd/Rank2Cert461.lean — T39 cycle 1078 (goal G712): rank ≥ 2 for 3 of the 7 congruent curves in 92801–93000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert461
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (92865, (true, 8413569, 5, 23457030372), (true, 78548470225, 243, 21960676348972300)),
   (92874, (true, 452929, 2, 174377665), (true, 99372, 1, 11141676)),
   (92939, (true, 665973, 1, 538163472), (true, 107100, 1, 17418030))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert461

#print axioms Rank2Cert461.on_curve
#print axioms Rank2Cert461.indep
#print axioms Rank2Cert461.count
