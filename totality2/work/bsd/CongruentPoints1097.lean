/-
  bsd/CongruentPoints1097.lean — T39 goal G895: points for congruent curves in 218201–218400 with Tunnell A = 2B
  (n = 218209, 218262, 218270, 218285, 218302, 218315, 218351, 218362, 218365, 218379, 218395), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1097
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (218209, true, 24501327841, 193, 3617986236315360),
   (218262, true, 9182514, 5, 22379829912),
   (218270, true, 77590386, 11, 642645937584),
   (218285, true, 12791501, 1, 45742407576),
   (218302, false, 1062963650, 417, 1237139566888960),
   (218315, true, 54797283315, 251, 12416758146897000),
   (218351, true, 4110938727025, 4257, 2259803509694066440),
   (218362, false, 6534047, 12, 78622299665),
   (218365, true, 8541565, 1, 24955381200),
   (218379, false, 139167, 2, 321703767),
   (218395, true, 607600, 1, 441963900)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints1097

#print axioms CongruentPoints1097.on_curve
#print axioms CongruentPoints1097.indep
#print axioms CongruentPoints1097.count
