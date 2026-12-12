/-
  bsd/Rank2Cert820.lean — T39 cycle 1962 (goal G859): rank ≥ 2 for 2 of the 3 congruent curves in 164601–164800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert820
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (164697, (false, 18956223, 179, 22975493729760), (true, 3224536225, 109, 145537023531160)),
   (164761, (true, 117643473025, 253, 40188301261413240), (true, 2818305645961, 1085, 4720099880685182916))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert820

#print axioms Rank2Cert820.on_curve
#print axioms Rank2Cert820.indep
#print axioms Rank2Cert820.count
