/-
  bsd/CongruentPoints679.lean — T39 goal G839: points for congruent curves in 134601–134800 with Tunnell A = 2B
  (n = 134615, 134643, 134695, 134734, 134745, 134779), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints679
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (134615, true, 42301382929, 127, 8688784512071508),
   (134643, true, 4414107, 1, 9269624700),
   (134695, true, 3335104, 3, 5674059208),
   (134734, false, 8303, 24, 7071592121),
   (134745, true, 135759, 1, 6102252),
   (134779, true, 3234083161, 154, 27987463311765)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints679

#print axioms CongruentPoints679.on_curve
#print axioms CongruentPoints679.indep
#print axioms CongruentPoints679.count
