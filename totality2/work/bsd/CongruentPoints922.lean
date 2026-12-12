/-
  bsd/CongruentPoints922.lean — T39 goal G877: points for congruent curves in 183201–183400 with Tunnell A = 2B
  (n = 183201, 183207, 183239, 183241, 183274, 183305, 183314, 183337, 183362, 183399), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints922
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (183201, true, 34031600961, 194, 6147830427503175),
   (183207, true, 210913318009, 895, 69570192092744152),
   (183239, true, 2549760659209, 3705, 666866576375985448),
   (183241, false, 55223, 1, 41058864),
   (183274, true, 314678, 1, 143493168),
   (183305, false, 152100, 1, 39898950),
   (183314, true, 287282, 1, 118557264),
   (183337, true, 15924673249, 190, 1827800643846057),
   (183362, true, 19381538, 7, 75604061280),
   (183399, true, 65045911681, 525, 10440289245606704)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints922

#print axioms CongruentPoints922.on_curve
#print axioms CongruentPoints922.indep
#print axioms CongruentPoints922.count
