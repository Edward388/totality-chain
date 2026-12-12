/-
  bsd/Rank2Cert165.lean — T39 cycle 521 (goal G237): rank ≥ 2 for 3 of the 6 congruent curves in 33601–33800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert165
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (33649, (true, 1792252, 3, 2364876514), (true, 119232, 1, 39497256)),
   (33769, (true, 52993546899912529, 150403, 12198020457371908447805160), (true, 219429383296201, 4577, 3250423257638992595160)),
   (33785, (true, 1357225, 6, 701685325), (true, 39115563334349401, 730450, 6865673598490597954534101))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert165

#print axioms Rank2Cert165.on_curve
#print axioms Rank2Cert165.indep
#print axioms Rank2Cert165.count
