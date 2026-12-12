/-
  bsd/Rank2Cert996.lean — T39 cycle 2348 (goal G885): rank ≥ 2 for 3 of the 10 congruent curves in 199801–200000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert996
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (199810, (true, 7331490, 1, 19843899600), (true, 15191854814929, 1312, 59197705188404737383)),
   (199841, (true, 118505713, 9, 1277965608992), (true, 27766556689, 345, 2387010049217488)),
   (199955, (true, 1125461, 1, 1174981284), (true, 13207069120, 23, 1517734291966200))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert996

#print axioms Rank2Cert996.on_curve
#print axioms Rank2Cert996.indep
#print axioms Rank2Cert996.count
