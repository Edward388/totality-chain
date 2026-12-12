/-
  bsd/Rank2Cert111.lean — T39 cycle 462 (goal G179): rank ≥ 2 for 4 of the 6 congruent curves in 22801–23000 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert111
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (22810, (false, 14400, 1, 2122800), (true, 3831610, 1, 7500051600)),
   (22865, (true, 1809025, 7, 1910330400), (true, 9118149121, 297, 849115564314344)),
   (22890, (true, 2851440, 7, 4426860600), (true, 189525, 1, 81904725)),
   (22945, (false, 20736, 1, 1414512), (true, 59636082025, 627, 14395870576341800))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert111

#print axioms Rank2Cert111.on_curve
#print axioms Rank2Cert111.indep
#print axioms Rank2Cert111.count
