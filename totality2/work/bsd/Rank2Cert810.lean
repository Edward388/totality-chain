/-
  bsd/Rank2Cert810.lean — T39 cycle 1942 (goal G858): rank ≥ 2 for 6 of the 9 congruent curves in 162601–162800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert810
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (162609, (false, 823296, 5, 3612172608), (true, 1527654187937089, 32039, 59351204934238721872040)),
   (162610, (false, 13528046, 15, 125033054608), (true, 90195525, 17, 731141628525)),
   (162626, (false, 269125046, 123, 40120233840280), (false, 23717294527, 4438, 493270613512831167)),
   (162690, (true, 171394, 1, 22324672), (true, 286110, 1, 125888400)),
   (162714, (true, 5892486, 1, 14298227280), (true, 1170470874093, 143, 1266307450223539023)),
   (162715, (true, 204474340315, 561, 89514240436766600), (false, 249324635, 47, 4088135591400))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert810

#print axioms Rank2Cert810.on_curve
#print axioms Rank2Cert810.indep
#print axioms Rank2Cert810.count
