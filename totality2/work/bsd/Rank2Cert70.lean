/-
  bsd/Rank2Cert70.lean — T39 cycle 417 (goal G133): rank ≥ 2 for 7 of the 8 congruent curves in 14601–14800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert70
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (14610, (false, 79350, 7, 200417400), (true, 2371690, 1, 3652402600)),
   (14649, (true, 3764793, 16, 643779603), (false, 55331072, 427, 19863467411248)),
   (14658, (true, 3669708, 1, 7029813420), (false, 262766, 5, 130930352)),
   (14705, (false, 1936, 1, 641388), (true, 170903329, 87, 1695451698008)),
   (14722, (true, 801378, 7, 312448800), (true, 3187313, 2, 5689353705)),
   (14763, (true, 8968323, 23, 13204130940), (true, 14812, 1, 146510)),
   (14794, (false, 909194, 49, 33858190080), (true, 2339173225, 344, 75034540168245))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 7 := rfl

end Rank2Cert70

#print axioms Rank2Cert70.on_curve
#print axioms Rank2Cert70.indep
#print axioms Rank2Cert70.count
