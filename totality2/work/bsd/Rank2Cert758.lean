/-
  bsd/Rank2Cert758.lean — T39 cycle 1708 (goal G848): rank ≥ 2 for 2 of the 10 congruent curves in 152201–152400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert758
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (152234, (false, 38452063, 16, 39339858831), (true, 26254494, 5, 133104842472)),
   (152306, (true, 4027122, 1, 8075721984), (false, 8827903, 8, 12280540671))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert758

#print axioms Rank2Cert758.on_curve
#print axioms Rank2Cert758.indep
#print axioms Rank2Cert758.count
