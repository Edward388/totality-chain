/-
  bsd/Rank2Cert200.lean — T39 cycle 561 (goal G275): rank ≥ 2 for 2 of the 3 congruent curves in 40601–40800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert200
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (40651, (true, 2588573, 1, 4164252612), (true, 32954269663205881, 832762, 3098010613172456157260475)),
   (40745, (true, 650905, 3, 433871900), (true, 248454745, 71, 2203499390400))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert200

#print axioms Rank2Cert200.on_curve
#print axioms Rank2Cert200.indep
#print axioms Rank2Cert200.count
