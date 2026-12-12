/-
  bsd/Rank2Cert875.lean — T39 cycle 2090 (goal G873): rank ≥ 2 for 2 of the 7 congruent curves in 175601–175800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert875
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (175674, (false, 3505683, 7, 14720064561), (true, 559728, 1, 397600632)),
   (175729, (true, 4199153, 1, 8597296848), (true, 1634643678679104025, 2306691, 1714278078863197949443513960))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert875

#print axioms Rank2Cert875.on_curve
#print axioms Rank2Cert875.indep
#print axioms Rank2Cert875.count
