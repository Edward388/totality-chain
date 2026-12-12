/-
  bsd/Rank2Cert790.lean — T39 cycle 1894 (goal G856): rank ≥ 2 for 2 of the 6 congruent curves in 158601–158800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert790
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (158610, (true, 8221285, 7, 7686901475), (true, 439995840, 1, 9229386373200)),
   (158730, (false, 30, 1, 869400), (true, 9750906, 5, 27813129696))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert790

#print axioms Rank2Cert790.on_curve
#print axioms Rank2Cert790.indep
#print axioms Rank2Cert790.count
