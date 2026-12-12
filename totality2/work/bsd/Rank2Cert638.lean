/-
  bsd/Rank2Cert638.lean — T39 cycle 1468 (goal G835): rank ≥ 2 for 3 of the 6 congruent curves in 128201–128400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert638
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (128345, (true, 226473920, 23, 3251457760200), (false, 5037556111, 416, 1535351300368137)),
   (128369, (true, 42504113, 17, 135237251688), (true, 87869638033865689, 547155, 23423706899757633664440512)),
   (128370, (true, 3783025, 2, 7289889175), (true, 7217100, 7, 9505989900))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert638

#print axioms Rank2Cert638.on_curve
#print axioms Rank2Cert638.indep
#print axioms Rank2Cert638.count
