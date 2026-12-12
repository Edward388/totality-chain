/-
  bsd/Rank2Cert439.lean — T39 cycle 1028 (goal G680): rank ≥ 2 for 2 of the 8 congruent curves in 88401–88600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert439
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (88426, (false, 103580438, 159, 22727224958464), (true, 248395436, 17, 3894079224660)),
   (88465, (false, 624260, 3, 390449150), (false, 9485060, 19, 93917364450))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert439

#print axioms Rank2Cert439.on_curve
#print axioms Rank2Cert439.indep
#print axioms Rank2Cert439.count
