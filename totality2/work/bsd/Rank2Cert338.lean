/-
  bsd/Rank2Cert338.lean — T39 cycle 755 (goal G468): rank ≥ 2 for 2 of the 9 congruent curves in 68201–68400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert338
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (68289, (true, 69628, 1, 3585842), (true, 18268495921, 158, 2458413679388095)),
   (68322, (true, 150479977, 46, 512275253525), (true, 4981686736534225, 20286, 351607155308668749409415))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert338

#print axioms Rank2Cert338.on_curve
#print axioms Rank2Cert338.indep
#print axioms Rank2Cert338.count
