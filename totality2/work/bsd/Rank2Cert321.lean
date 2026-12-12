/-
  bsd/Rank2Cert321.lean — T39 cycle 702 (goal G415): rank ≥ 2 for 3 of the 10 congruent curves in 64801–65000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert321
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (64889, (false, 387617, 3, 271958248), (true, 134898271225, 321, 49485214521133120)),
   (64930, (true, 14106150, 11, 44002132200), (false, 6470199, 10, 1382903451)),
   (64970, (true, 2029289, 2, 2866982187), (true, 6358653159769, 1034, 16033258306226024253))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert321

#print axioms Rank2Cert321.on_curve
#print axioms Rank2Cert321.indep
#print axioms Rank2Cert321.count
