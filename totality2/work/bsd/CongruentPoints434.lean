/-
  bsd/CongruentPoints434.lean — T39 goal G657: points for congruent curves in 85601–85800 with Tunnell A = 2B
  (n = 85610, 85629, 85646, 85655, 85690, 85702, 85705, 85766, 85767, 85785, 85791), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints434
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (85610, true, 4219614, 5, 7470084888),
   (85629, true, 152421, 1, 49228740),
   (85646, false, 4968403, 109, 2268105810399),
   (85655, true, 1671583225, 87, 62993001172400),
   (85690, false, 1361610, 13, 16823448000),
   (85702, false, 3080162, 9, 10918268360),
   (85705, true, 469225, 2, 219463725),
   (85766, true, 2478186, 5, 1956114816),
   (85767, true, 537993, 2, 303966045),
   (85785, true, 86640, 1, 3573900),
   (85791, false, 6084, 1, 6674850)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints434

#print axioms CongruentPoints434.on_curve
#print axioms CongruentPoints434.indep
#print axioms CongruentPoints434.count
