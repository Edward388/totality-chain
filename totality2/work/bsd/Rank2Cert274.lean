/-
  bsd/Rank2Cert274.lean — T39 cycle 644 (goal G356): rank ≥ 2 for 2 of the 7 congruent curves in 55401–55600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert274
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (55426, (false, 219303, 2, 15238461), (true, 21180650, 19, 31974309240)),
   (55555, (true, 75645, 1, 14120400), (true, 230625, 2, 29627625))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert274

#print axioms Rank2Cert274.on_curve
#print axioms Rank2Cert274.indep
#print axioms Rank2Cert274.count
