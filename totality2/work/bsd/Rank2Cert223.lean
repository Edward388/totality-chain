/-
  bsd/Rank2Cert223.lean — T39 cycle 588 (goal G302): rank ≥ 2 for 4 of the 7 congruent curves in 45201–45400 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert223
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (45201, (true, 19092207, 13, 76454181396), (true, 7124084409, 97, 600230849205780)),
   (45313, (false, 147112553, 963, 509680003598360), (true, 6274699369, 285, 402550267801528)),
   (45339, (false, 1096772, 1059, 53250297015322), (true, 307461, 1, 168620760)),
   (45370, (true, 28501434, 1, 152159655648), (true, 1251142917025, 2608, 1356223652646301425))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert223

#print axioms Rank2Cert223.on_curve
#print axioms Rank2Cert223.indep
#print axioms Rank2Cert223.count
