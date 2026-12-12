/-
  bsd/CongruentPoints530.lean — T39 goal G779: points for congruent curves in 104801–105000 with Tunnell A = 2B
  (n = 104801, 104807, 104834, 104853, 104866, 104873, 104902, 104926, 104945, 104951, 104974, 104979, 104986, 104995), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints530
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (104801, true, 18462842579281, 13209, 10971179449018485040),
   (104807, true, 224325653783, 841, 100278884816990880),
   (104834, false, 1150, 1, 3554880),
   (104853, false, 1886547, 7, 6563898900),
   (104866, true, 133179585822796692001, 26952458, 1260682516000475411543996715375),
   (104873, true, 2775709225, 49, 145635277079160),
   (104902, false, 429124582, 79, 10242580450320),
   (104926, false, 13319783, 78, 2329304893469),
   (104945, true, 11669884, 9, 27313363502),
   (104951, false, 5582143, 11, 26949411216),
   (104974, true, 208658, 1, 82372752),
   (104979, true, 13941711100, 253, 1442344639016870),
   (104986, false, 28322, 1, 17013192),
   (104995, true, 18221405, 11, 55757499300)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints530

#print axioms CongruentPoints530.on_curve
#print axioms CongruentPoints530.indep
#print axioms CongruentPoints530.count
