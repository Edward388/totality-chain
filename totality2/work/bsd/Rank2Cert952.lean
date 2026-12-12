/-
  bsd/Rank2Cert952.lean — T39 cycle 2260 (goal G881): rank ≥ 2 for 2 of the 10 congruent curves in 191001–191200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert952
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (191105, (true, 53802194209, 427, 9508864822697652), (true, 34990455433514494225, 10943228, 156568208703871543950019779975)),
   (191114, (false, 379456, 5, 2933858928), (true, 4934314, 1, 10952523120))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert952

#print axioms Rank2Cert952.on_curve
#print axioms Rank2Cert952.indep
#print axioms Rank2Cert952.count
