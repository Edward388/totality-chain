/-
  bsd/Rank2Cert309.lean — T39 cycle 682 (goal G394): rank ≥ 2 for 3 of the 9 congruent curves in 62401–62600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert309
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (62402, (false, 5333378, 17, 39785366880), (false, 410000, 3, 245762200)),
   (62489, (false, 45927, 1, 9081072), (false, 973903, 4, 223217001)),
   (62491, (true, 567853, 3, 59056712), (true, 88412, 1, 18596466))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert309

#print axioms Rank2Cert309.on_curve
#print axioms Rank2Cert309.indep
#print axioms Rank2Cert309.count
