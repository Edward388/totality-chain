/-
  bsd/Rank2Cert559.lean — T39 cycle 1294 (goal G784): rank ≥ 2 for 2 of the 7 congruent curves in 112401–112600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert559
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (112489, (false, 98192, 1, 17197812), (false, 46338617, 21, 120557756852)),
   (112497, (false, 86247, 1, 21212100), (true, 467313, 2, 86178015))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert559

#print axioms Rank2Cert559.on_curve
#print axioms Rank2Cert559.indep
#print axioms Rank2Cert559.count
