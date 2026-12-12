/-
  bsd/CongruentPoints619.lean — T39 goal G820: points for congruent curves in 122601–122800 with Tunnell A = 2B
  (n = 122605, 122615, 122619, 122655, 122689, 122734, 122757, 122766, 122774, 122779, 122785), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints619
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (122605, false, 57253311, 76, 5340865932513),
   (122615, true, 232108623895287841, 282795, 111724649971765130491381736),
   (122619, false, 73947, 1, 26598312),
   (122655, false, 50625, 1, 25137000),
   (122689, true, 2322565249, 97, 97126703277360),
   (122734, false, 436, 11, 310094100),
   (122757, false, 32838203, 811, 462676701229300),
   (122766, true, 230917, 1, 93983219),
   (122774, false, 50868, 7, 1356779556),
   (122779, true, 234171, 1, 96493320),
   (122785, true, 491985, 2, 20216625)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints619

#print axioms CongruentPoints619.on_curve
#print axioms CongruentPoints619.indep
#print axioms CongruentPoints619.count
