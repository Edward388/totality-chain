/-
  bsd/Rank2Cert587.lean — T39 cycle 1358 (goal G806): rank ≥ 2 for 3 of the 6 congruent curves in 118001–118200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert587
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (118001, (true, 44486377, 8, 292408956021), (false, 1476498257, 497, 1118554122530832)),
   (118066, (true, 37128650, 17, 89197868760), (true, 19535382, 11, 58892664936)),
   (118105, (false, 7252911, 8, 5731690713), (true, 770708380, 3, 21396104417350))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert587

#print axioms Rank2Cert587.on_curve
#print axioms Rank2Cert587.indep
#print axioms Rank2Cert587.count
