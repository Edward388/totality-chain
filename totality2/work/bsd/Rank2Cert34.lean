/-
  bsd/Rank2Cert34.lean — T39 cycle 374 (goal G95): rank ≥ 2 for 6 of the 10 congruent curves in 7401–7600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert34
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (7410, (true, 610090, 9, 85412600), (true, 11466, 1, 936936)),
   (7426, (false, 204711743, 168, 643318766369), (false, 604065150, 737, 98018086595520)),
   (7449, (true, 474721, 2, 326437865), (true, 308919, 5, 136993428)),
   (7473, (true, 20727, 1, 2783340), (false, 65110463, 488, 14350570363745)),
   (7579, (true, 80613, 1, 22786608), (false, 93892733, 449, 14777434266804)),
   (7585, (false, 5184, 1, 398664), (true, 9225, 1, 504300))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 6 := rfl

end Rank2Cert34

#print axioms Rank2Cert34.on_curve
#print axioms Rank2Cert34.indep
#print axioms Rank2Cert34.count
