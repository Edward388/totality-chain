/-
  bsd/Rank2Cert959.lean — T39 cycle 2274 (goal G882): rank ≥ 2 for 1 of the 6 congruent curves in 192401–192600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert959
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (192530, (true, 285136930, 21, 4596407311600), (true, 16478898855241, 8806, 28315254163046509989))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 1 := rfl

end Rank2Cert959

#print axioms Rank2Cert959.on_curve
#print axioms Rank2Cert959.indep
#print axioms Rank2Cert959.count
