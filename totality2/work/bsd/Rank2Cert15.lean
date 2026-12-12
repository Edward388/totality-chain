/-
  bsd/Rank2Cert15.lean — T39 cycle 343 (goal G73): rank ≥ 2 for 6 of the 10 congruent curves in 3601–3800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert15
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (3601, (true, 1338649, 18, 759344885), (false, 298116, 53, 5520504990)),
   (3634, (true, 5202, 1, 268464), (true, 5888, 1, 355488)),
   (3674, (true, 23276, 1, 3506580), (true, 377542, 7, 203907264)),
   (3705, (true, 105625, 1, 34307000), (true, 3900, 1, 76050)),
   (3746, (false, 853776, 137, 64960424760), (true, 2884802, 23, 3560801664)),
   (3794, (true, 38642, 1, 7559376), (true, 314608, 1, 176450568))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert15

#print axioms Rank2Cert15.on_curve
#print axioms Rank2Cert15.indep
#print axioms Rank2Cert15.count
