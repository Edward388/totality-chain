/-
  bsd/Rank2Cert23.lean — T39 cycle 353 (goal G81): rank ≥ 2 for 3 of the 7 congruent curves in 5201–5400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert23
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (5226, (true, 53868, 1, 12443508), (true, 58357, 3, 8345051)),
   (5306, (true, 287282, 7, 65500296), (false, 131383, 22, 929636379)),
   (5394, (false, 1821606, 101, 74223733320), (true, 55738, 3, 6465608))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert23

#print axioms Rank2Cert23.on_curve
#print axioms Rank2Cert23.indep
#print axioms Rank2Cert23.count
