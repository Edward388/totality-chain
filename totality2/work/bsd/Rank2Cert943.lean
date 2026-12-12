/-
  bsd/Rank2Cert943.lean — T39 cycle 2240 (goal G880): rank ≥ 2 for 2 of the 9 congruent curves in 189201–189400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert943
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (189210, (true, 25038960, 11, 50733545400), (true, 765850, 1, 649440800)),
   (189394, (false, 800665664, 1759, 16581472394348400), (true, 6778722889, 70, 552857623839963))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert943

#print axioms Rank2Cert943.on_curve
#print axioms Rank2Cert943.indep
#print axioms Rank2Cert943.count
