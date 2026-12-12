/-
  bsd/Rank2Cert1165.lean — T39 cycle 2686 (goal G902): rank ≥ 2 for 2 of the 9 congruent curves in 233601–233800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert1165
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (233682, (true, 20759244, 5, 90761301972), (true, 394114350, 41, 633723305040)),
   (233761, (true, 1809025, 2, 2082911385), (true, 6461884, 5, 7009404402))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 2 := rfl

end Rank2Cert1165

#print axioms Rank2Cert1165.on_curve
#print axioms Rank2Cert1165.indep
#print axioms Rank2Cert1165.count
