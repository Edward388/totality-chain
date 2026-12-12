/-
  bsd/Rank2Cert140.lean — T39 cycle 493 (goal G210): rank ≥ 2 for 4 of the 10 congruent curves in 28601–28800 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert140
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (28618, (true, 12357441, 20, 16363390239), (true, 3726980401, 310, 153557822510601)),
   (28633, (true, 11761313, 8, 39842551665), (true, 425037804438025, 120596, 1755506529156340253595)),
   (28658, (false, 10288400, 31, 81941477640), (true, 13446881, 20, 25777112529)),
   (28770, (false, 286286, 5, 353040688), (true, 1188030, 1, 1294534800))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 4 := rfl

end Rank2Cert140

#print axioms Rank2Cert140.on_curve
#print axioms Rank2Cert140.indep
#print axioms Rank2Cert140.count
