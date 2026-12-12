/-
  bsd/Rank2Cert435.lean — T39 cycle 1020 (goal G669): rank ≥ 2 for 3 of the 9 congruent curves in 87601–87800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert435
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (87601, (false, 2076481, 41, 212176644240), (false, 2873, 3, 42258736)),
   (87666, (true, 191634, 1, 74597040), (true, 6165790576201, 4300, 14771740756876373051)),
   (87730, (false, 19220, 23, 6433991100), (false, 914339606, 1143, 3465616770020872))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert435

#print axioms Rank2Cert435.on_curve
#print axioms Rank2Cert435.indep
#print axioms Rank2Cert435.count
