/-
  bsd/Rank2Cert863.lean — T39 cycle 2066 (goal G872): rank ≥ 2 for 2 of the 9 congruent curves in 173201–173400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert863
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (173201, (true, 292854769, 30, 4242680304353), (false, 660585867527, 2977, 1126154689046448732)),
   (173355, (true, 62903100, 7, 494324011350), (true, 286209105, 8, 4838364920025))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert863

#print axioms Rank2Cert863.on_curve
#print axioms Rank2Cert863.indep
#print axioms Rank2Cert863.count
