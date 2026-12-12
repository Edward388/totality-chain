/-
  bsd/Rank2Cert895.lean — T39 cycle 2136 (goal G875): rank ≥ 2 for 3 of the 9 congruent curves in 179601–179800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert895
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (179745, (false, 23142945, 19, 291627913500), (true, 14169389850625, 3794, 52440037522071601625)),
   (179746, (false, 4903983, 8, 23044261401), (true, 4455133, 1, 9395875497)),
   (179795, (false, 73205, 3, 437366600), (false, 1514051, 3, 702633932))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert895

#print axioms Rank2Cert895.on_curve
#print axioms Rank2Cert895.indep
#print axioms Rank2Cert895.count
