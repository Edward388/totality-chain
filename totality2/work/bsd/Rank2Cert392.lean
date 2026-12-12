/-
  bsd/Rank2Cert392.lean — T39 cycle 916 (goal G611): rank ≥ 2 for 2 of the 8 congruent curves in 79001–79200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert392
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (79035, (true, 86640, 1, 10448100), (true, 10066485, 7, 29480536800)),
   (79169, (false, 2128137232, 521, 986484662665788), (true, 14616901158742129, 428172, 209167169753849896497545))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert392

#print axioms Rank2Cert392.on_curve
#print axioms Rank2Cert392.indep
#print axioms Rank2Cert392.count
