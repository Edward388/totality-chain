/-
  bsd/Rank2Cert941.lean — T39 cycle 2236 (goal G880): rank ≥ 2 for 1 of the 7 congruent curves in 188801–189000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert941
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (188914, (false, 83283422, 27, 1000957795712), (true, 26164589, 1, 133831872735))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 1 := rfl

end Rank2Cert941

#print axioms Rank2Cert941.on_curve
#print axioms Rank2Cert941.indep
#print axioms Rank2Cert941.count
