/-
  bsd/Rank2Cert1177.lean — T39 cycle 2722 (goal G904): rank ≥ 2 for 5 of the 8 congruent curves in 236001–236200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1177
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (236130, (true, 22343070, 1, 105606345600), (true, 23933314, 9, 70382542112)),
   (236138, (true, 19460574, 5, 81803273832), (false, 25004333963, 951, 33538010523597125)),
   (236145, (true, 331695, 1, 134152200), (true, 28145095225, 99, 4705769892210400)),
   (236170, (false, 4864475, 31, 500456493075), (false, 2498571250, 887, 9287066834871000)),
   (236171, (true, 17916769, 6, 66755746135), (true, 519710283981840659929, 2747040, 11847846325693665989102693253533))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 5 := rfl

end Rank2Cert1177

#print axioms Rank2Cert1177.on_curve
#print axioms Rank2Cert1177.indep
#print axioms Rank2Cert1177.count
