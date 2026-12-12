/-
  bsd/Rank2Cert268.lean — T39 cycle 637 (goal G350): rank ≥ 2 for 3 of the 6 congruent curves in 54201–54400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert268
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (54210, (false, 404010, 7, 1668742200), (false, 975, 8, 108333225)),
   (54385, (true, 10539280921, 58, 1081810088651019), (true, 79605801025, 658, 21455331085304775)),
   (54395, (true, 19932220, 19, 15269504250), (false, 4295345680, 359, 363116564106900))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert268

#print axioms Rank2Cert268.on_curve
#print axioms Rank2Cert268.indep
#print axioms Rank2Cert268.count
