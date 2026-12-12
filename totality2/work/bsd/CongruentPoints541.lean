/-
  bsd/CongruentPoints541.lean — T39 goal G780: points for congruent curves in 107001–107200 with Tunnell A = 2B
  (n = 107029, 107030, 107045, 107051, 107066, 107070, 107111, 107139, 107151, 107191), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints541
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (107029, false, 20215117, 17, 105261070668),
   (107030, true, 74385850, 3, 641503570400),
   (107045, true, 6765244, 3, 17417120678),
   (107051, true, 22614757052269369, 82866, 3399056117218975361709275),
   (107066, true, 5778113, 4, 13264813023),
   (107070, true, 460401, 2, 114639849),
   (107111, true, 7917618361, 257, 316340620628760),
   (107139, true, 111747, 1, 10616544),
   (107151, true, 3433609, 5, 3980214352),
   (107191, false, 1225, 1, 3751440)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints541

#print axioms CongruentPoints541.on_curve
#print axioms CongruentPoints541.indep
#print axioms CongruentPoints541.count
