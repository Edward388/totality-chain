/-
  bsd/CongruentPoints199.lean — T39 goal G264: points for congruent curves in 38601–38800 with Tunnell A = 2B
  (n = 38623, 38633, 38690, 38695, 38719, 38731, 38743, 38751, 38766, 38777, 38793, 38795), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints199
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (38623, true, 35871223609, 185, 6789287651751852),
   (38633, true, 2432955625, 241, 46387545118200),
   (38690, true, 1755625, 6, 1416087125),
   (38695, true, 63900, 1, 12854550),
   (38719, false, 1776889, 37, 70617701160),
   (38731, true, 135531, 1, 47814360),
   (38743, false, 1664100, 13, 8169011430),
   (38751, true, 32334353805448249, 816455, 3497212585555625946297932),
   (38766, true, 393198, 1, 245355552),
   (38777, false, 861184, 5, 413087136),
   (38793, true, 1204513, 4, 1132928335),
   (38795, true, 28171944025, 542, 4324335213458325)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints199

#print axioms CongruentPoints199.on_curve
#print axioms CongruentPoints199.indep
#print axioms CongruentPoints199.count
