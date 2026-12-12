/-
  bsd/Rank2Cert249.lean — T39 cycle 617 (goal G330): rank ≥ 2 for 2 of the 6 congruent curves in 50401–50600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert249
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (50466, (true, 2334462, 1, 3565978416), (true, 15730067158, 289, 1900712847856888)),
   (50585, (true, 456775, 3, 25081100), (true, 3920023809025, 1119, 7760261486704544900))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert249

#print axioms Rank2Cert249.on_curve
#print axioms Rank2Cert249.indep
#print axioms Rank2Cert249.count
