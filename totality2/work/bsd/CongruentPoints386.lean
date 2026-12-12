/-
  bsd/CongruentPoints386.lean — T39 goal G591: points for congruent curves in 76001–76200 with Tunnell A = 2B
  (n = 76038, 76042, 76043, 76115, 76143, 76153), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints386
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (76038, false, 10652014650, 793, 4811053734729360),
   (76042, true, 114856954522, 347, 38801774487599760),
   (76043, true, 857212, 3, 477895690),
   (76115, true, 91315774225, 232, 27566472372013575),
   (76143, true, 89472289008, 409, 26490297080867940),
   (76153, false, 4626783, 8, 3295117455)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints386

#print axioms CongruentPoints386.on_curve
#print axioms CongruentPoints386.indep
#print axioms CongruentPoints386.count
