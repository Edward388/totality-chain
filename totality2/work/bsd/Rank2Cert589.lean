/-
  bsd/Rank2Cert589.lean — T39 cycle 1362 (goal G806): rank ≥ 2 for 2 of the 8 congruent curves in 118401–118600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert589
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (118545, (true, 471345, 1, 313198200), (false, 336054705, 97, 19496981057400)),
   (118594, (false, 86247, 2, 136992093), (true, 1120021, 3, 359232965))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert589

#print axioms Rank2Cert589.on_curve
#print axioms Rank2Cert589.indep
#print axioms Rank2Cert589.count
