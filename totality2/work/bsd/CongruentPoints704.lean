/-
  bsd/CongruentPoints704.lean — T39 goal G841: points for congruent curves in 139601–139800 with Tunnell A = 2B
  (n = 139605, 139615, 139651, 139665, 139667, 139674, 139678, 139687, 139790), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints704
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (139605, true, 2318805, 1, 3524583600),
   (139615, false, 3136441, 5, 2712265248),
   (139651, true, 67843712659, 21, 17671126271886100),
   (139665, true, 545980599025, 683, 400545132195644900),
   (139667, true, 3448464133140625, 82296, 194739026414638438802375),
   (139674, true, 298374, 1, 144022320),
   (139678, false, 1757007, 16, 47340168855),
   (139687, true, 477553609, 20, 10364301177477),
   (139790, true, 1376410, 3, 654963400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints704

#print axioms CongruentPoints704.on_curve
#print axioms CongruentPoints704.indep
#print axioms CongruentPoints704.count
