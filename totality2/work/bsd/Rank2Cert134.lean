/-
  bsd/Rank2Cert134.lean — T39 cycle 486 (goal G203): rank ≥ 2 for 3 of the 6 congruent curves in 27401–27600 with
  Tunnell A = 2B and root number +1 (n ≡ 1, 2, 3 mod 8), from two points (bsd_quartic.c, box 2000 / 6000, Mac) whose
  2-descent images are independent of each other and of the torsion images (as Rank2Cert).
-/
import bsd.Rank2Cert

namespace Rank2Cert134
open CongruentPoints5 DescentCert Rank2Cert

def rows : List (Nat × (Bool × Nat × Nat × Nat) × (Bool × Nat × Nat × Nat)) := [
   (27401, (true, 474721, 2, 318245655), (true, 44771072, 37, 163529230416)),
   (27451, (true, 812374777791721, 64236, 22928282467183300047605), (true, 1980872017, 24, 88159839164839)),
   (27555, (true, 1255005, 1, 1405605600), (true, 95139, 1, 28087488))]

set_option maxRecDepth 100000 in
theorem on_curve : rows.all (fun (n, p, q) => onC n p.1 p.2.1 p.2.2.1 p.2.2.2 && onC n q.1 q.2.1 q.2.2.1 q.2.2.2) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : rows.all indepRow = true := rfl
theorem count : rows.length = 3 := rfl

end Rank2Cert134

#print axioms Rank2Cert134.on_curve
#print axioms Rank2Cert134.indep
#print axioms Rank2Cert134.count
