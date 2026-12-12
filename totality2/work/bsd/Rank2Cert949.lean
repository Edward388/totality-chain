/-
  bsd/Rank2Cert949.lean — T39 cycle 2254 (goal G881): rank ≥ 2 for 2 of the 7 congruent curves in 190401–190600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert949
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (190515, (false, 3627975, 8, 22172339475), (true, 4810850023225, 3806, 8643128118312565925)),
   (190554, (false, 112896, 1, 51579360), (true, 191646, 1, 8943480))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert949

#print axioms Rank2Cert949.on_curve
#print axioms Rank2Cert949.indep
#print axioms Rank2Cert949.count
