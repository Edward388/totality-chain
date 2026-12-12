/-
  bsd/CongruentPoints484.lean — T39 goal G729: points for congruent curves in 95601–95800 with Tunnell A = 2B
  (n = 95693, 95730, 95765, 95790), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints484
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (95693, true, 2437357, 1, 3802276920),
   (95730, true, 126150, 1, 29179800),
   (95765, true, 18444339, 11, 61628684712),
   (95790, true, 106090, 1, 14852600)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 4 := rfl

end CongruentPoints484

#print axioms CongruentPoints484.on_curve
#print axioms CongruentPoints484.indep
#print axioms CongruentPoints484.count
