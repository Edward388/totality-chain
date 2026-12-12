/-
  bsd/Rank2Cert267.lean — T39 cycle 636 (goal G349): rank ≥ 2 for 2 of the 7 congruent curves in 54001–54200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert267
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (54033, (true, 54208, 1, 1013320), (true, 148412593, 52, 317576927465)),
   (54131, (false, 3459463, 232, 5419086194739), (true, 376475, 1, 228595620))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert267

#print axioms Rank2Cert267.on_curve
#print axioms Rank2Cert267.indep
#print axioms Rank2Cert267.count
