/-
  bsd/Rank2Cert382.lean — T39 cycle 891 (goal G598): rank ≥ 2 for 3 of the 8 congruent curves in 77001–77200 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert382
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (77010, (true, 32853826, 11, 180579333376), (true, 698224, 1, 579875032)),
   (77066, (true, 317417, 2, 42635691), (true, 22223445354, 145, 3304149409830192)),
   (77129, (true, 347633, 1, 199857372), (true, 32515713, 4, 185279305407))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert382

#print axioms Rank2Cert382.on_curve
#print axioms Rank2Cert382.indep
#print axioms Rank2Cert382.count
