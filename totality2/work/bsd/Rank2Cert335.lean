/-
  bsd/Rank2Cert335.lean — T39 cycle 745 (goal G458): rank ≥ 2 for 3 of the 13 congruent curves in 67601–67800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert335
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (67691, (false, 3541903, 8, 4694845449), (true, 1140220351588201, 112994, 25114371257775857631405)),
   (67721, (false, 15424, 25, 5256562824), (true, 2655926416133761, 198021, 2460425243163688703240)),
   (67730, (false, 11008530, 31, 212846712000), (true, 735586448159809, 37750, 19777862479421058994623))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert335

#print axioms Rank2Cert335.on_curve
#print axioms Rank2Cert335.indep
#print axioms Rank2Cert335.count
