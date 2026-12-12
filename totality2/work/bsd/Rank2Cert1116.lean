/-
  bsd/Rank2Cert1116.lean — T39 cycle 2588 (goal G897): rank ≥ 2 for 2 of the 6 congruent curves in 223801–224000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1116
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (223905, (true, 183988255, 19, 2241926562700), (true, 624220, 1, 460362250)),
   (223995, (true, 37104547755, 133, 7106410674900900), (false, 27332751495, 1756, 114100803935160525))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1116

#print axioms Rank2Cert1116.on_curve
#print axioms Rank2Cert1116.indep
#print axioms Rank2Cert1116.count
