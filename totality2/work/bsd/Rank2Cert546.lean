/-
  bsd/Rank2Cert546.lean — T39 cycle 1264 (goal G781): rank ≥ 2 for 1 of the 7 congruent curves in 109801–110000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert546
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (109889, (false, 2311175711, 401, 842194724127120), (true, 222792909210001, 14178, 3309076967773918439215))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 1 := rfl

end Rank2Cert546

#print axioms Rank2Cert546.on_curve
#print axioms Rank2Cert546.indep
#print axioms Rank2Cert546.count
