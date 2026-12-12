/-
  bsd/Rank2Cert595.lean — T39 cycle 1374 (goal G806): rank ≥ 2 for 2 of the 8 congruent curves in 119601–119800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert595
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (119761, (true, 152561, 1, 36914760), (true, 1464561, 1, 1766462040)),
   (119795, (true, 7770620, 7, 14193743850), (true, 59230417129, 222, 14343293359655533))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert595

#print axioms Rank2Cert595.on_curve
#print axioms Rank2Cert595.indep
#print axioms Rank2Cert595.count
