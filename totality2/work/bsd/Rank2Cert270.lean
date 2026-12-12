/-
  bsd/Rank2Cert270.lean — T39 cycle 639 (goal G352): rank ≥ 2 for 3 of the 8 congruent curves in 54601–54800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert270
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (54641, (false, 48400, 1, 5578980), (true, 9962638889, 23, 994396885705860)),
   (54723, (false, 49284, 5, 303515514), (true, 2053056, 5, 2193433704)),
   (54786, (false, 268203, 19, 10241620389), (false, 44246687, 156, 8863798665617))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert270

#print axioms Rank2Cert270.on_curve
#print axioms Rank2Cert270.indep
#print axioms Rank2Cert270.count
