/-
  bsd/Rank2Cert1092.lean — T39 cycle 2540 (goal G895): rank ≥ 2 for 3 of the 6 congruent curves in 219001–219200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1092
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (219107, (true, 357532, 1, 168933870), (true, 4541554024448809, 136310, 135653084428390331015373)),
   (219146, (false, 118579, 35, 92442884031), (true, 456304, 1, 270360120)),
   (219153, (false, 1077066177, 421, 1274282680043340), (true, 5219918723490025, 115047, 313544674191852705148820))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert1092

#print axioms Rank2Cert1092.on_curve
#print axioms Rank2Cert1092.indep
#print axioms Rank2Cert1092.count
