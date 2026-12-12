/-
  bsd/Rank2Cert662.lean — T39 cycle 1516 (goal G837): rank ≥ 2 for 5 of the 8 congruent curves in 133001–133200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert662
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (133081, (true, 1509421102225, 3266, 630362285621998545), (true, 744285971376025, 45528, 18859233268178985834685)),
   (133114, (false, 1922, 1, 5835192), (false, 7595775, 8, 10632258945)),
   (133115, (false, 5217871, 8, 15383359767), (true, 4566640792455625, 166258, 182773815900597786895875)),
   (133161, (true, 1266993, 2, 1293989697), (false, 18813968, 13, 53559700676)),
   (133185, (false, 65559, 1, 29683836), (true, 1768872419941225, 83359, 63400522814576660689300))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert662

#print axioms Rank2Cert662.on_curve
#print axioms Rank2Cert662.indep
#print axioms Rank2Cert662.count
