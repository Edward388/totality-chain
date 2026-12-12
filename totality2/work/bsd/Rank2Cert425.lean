/-
  bsd/Rank2Cert425.lean — T39 cycle 998 (goal G657): rank ≥ 2 for 2 of the 4 congruent curves in 85601–85800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert425
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (85690, (false, 1361610, 13, 16823448000), (true, 1790921, 4, 1541982981)),
   (85785, (true, 86640, 1, 3573900), (true, 2281881, 5, 1177450596))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert425

#print axioms Rank2Cert425.on_curve
#print axioms Rank2Cert425.indep
#print axioms Rank2Cert425.count
