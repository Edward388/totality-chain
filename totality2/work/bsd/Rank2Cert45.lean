/-
  bsd/Rank2Cert45.lean — T39 cycle 385 (goal G106): rank ≥ 2 for 6 of the 10 congruent curves in 9601–9800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert45
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (9618, (true, 2202522, 11, 2775177720), (false, 1955180703, 1702, 1228924896170895)),
   (9641, (true, 48841, 1, 10581480), (false, 147591, 7, 172403400)),
   (9690, (true, 86640, 1, 25342200), (true, 21964, 1, 2921212)),
   (9730, (true, 19845, 1, 2436525), (false, 30926, 3, 14407568)),
   (9731, (true, 1465237, 7, 1677085236), (true, 5831533, 7, 14035163232)),
   (9779, (false, 48223, 4, 32686479), (false, 12880637, 39, 26693970688))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert45

#print axioms Rank2Cert45.on_curve
#print axioms Rank2Cert45.indep
#print axioms Rank2Cert45.count
