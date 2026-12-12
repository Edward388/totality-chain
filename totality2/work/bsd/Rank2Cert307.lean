/-
  bsd/Rank2Cert307.lean — T39 cycle 679 (goal G391): rank ≥ 2 for 4 of the 7 congruent curves in 62001–62200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert307
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (62090, (false, 29435, 3, 95739875), (true, 63695646, 13, 501406511256)),
   (62130, (true, 417453541, 1, 8529277002461), (false, 19266, 5, 215577648)),
   (62139, (false, 336875, 3, 259097300), (false, 35301, 275, 882923653332)),
   (62146, (true, 66654, 1, 6221040), (true, 1713454, 5, 945826608))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert307

#print axioms Rank2Cert307.on_curve
#print axioms Rank2Cert307.indep
#print axioms Rank2Cert307.count
