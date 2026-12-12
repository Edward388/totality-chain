/-
  bsd/Rank2Cert378.lean — T39 cycle 882 (goal G593): rank ≥ 2 for 2 of the 8 congruent curves in 76201–76400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert378
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (76377, (false, 139167, 2, 101458665), (true, 452720394025, 1118, 297761170150035955)),
   (76385, (true, 4527213675625, 3471, 9431549692894785500), (true, 2906989484958472225, 6079316, 1182499843184668622100116175))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert378

#print axioms Rank2Cert378.on_curve
#print axioms Rank2Cert378.indep
#print axioms Rank2Cert378.count
