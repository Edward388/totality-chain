/-
  bsd/CongruentPoints613.lean — T39 goal G815: points for congruent curves in 121401–121600 with Tunnell A = 2B
  (n = 121414, 121415, 121465, 121485, 121539, 121542, 121555, 121582, 121589), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints613
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (121414, true, 234610489, 32, 3047453547885),
   (121415, true, 86481597767986369, 217338, 25376309996435984152554247),
   (121465, true, 12407900575225, 10044, 6870820605483497075),
   (121485, false, 2477475, 29, 160766505900),
   (121539, true, 532257, 2, 158080329),
   (121542, true, 229842, 1, 93523320),
   (121555, true, 1116796, 3, 237267206),
   (121582, true, 393488106382, 249, 246784401566017280),
   (121589, false, 4975, 4, 137217465)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints613

#print axioms CongruentPoints613.on_curve
#print axioms CongruentPoints613.indep
#print axioms CongruentPoints613.count
