/-
  bsd/Rank2Cert88.lean — T39 cycle 438 (goal G155): rank ≥ 2 for 6 of the 8 congruent curves in 18201–18400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert88
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (18219, (false, 2742336, 13, 2318342040), (true, 53067, 1, 11481624)),
   (18265, (false, 451584, 5, 45469536), (true, 68954922985, 1538, 14112063809066925)),
   (18299, (true, 15923349, 7, 63439825800), (true, 16356029, 23, 53318912220)),
   (18330, (true, 25328394, 37, 17310148128), (true, 11199630, 19, 30239001000)),
   (18354, (true, 212268, 1, 97431012), (true, 24062094, 25, 103755749328)),
   (18377, (true, 931225, 7, 229029240), (true, 3080192, 11, 3740808960))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert88

#print axioms Rank2Cert88.on_curve
#print axioms Rank2Cert88.indep
#print axioms Rank2Cert88.count
