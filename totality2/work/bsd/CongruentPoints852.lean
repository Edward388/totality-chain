/-
  bsd/CongruentPoints852.lean — T39 goal G870: points for congruent curves in 169201–169400 with Tunnell A = 2B
  (n = 169206, 169210, 169211, 169214, 169274, 169278, 169286, 169291, 169323, 169330, 169334, 169346, 169366, 169369, 169383, 169395), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints852
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (169206, false, 6627606, 7, 12824890560),
   (169210, false, 90000, 1, 42987000),
   (169211, false, 41114087, 16, 87467744637),
   (169214, true, 396378, 1, 225671208),
   (169274, false, 301187789371, 5227, 2532742416995362845),
   (169278, false, 909674612, 211, 225642805983980),
   (169286, false, 4343092, 11, 41717442468),
   (169291, true, 141086332, 27, 812105375786),
   (169323, true, 1383123, 1, 1614403980),
   (169330, true, 411845, 1, 240929325),
   (169334, false, 7342379, 9, 31392534635),
   (169346, false, 164738, 1, 15925056),
   (169366, false, 92416, 1, 43146720),
   (169369, true, 8290213008529, 6853, 6727068962791420200),
   (169383, true, 73004073, 13, 573812013780),
   (169395, true, 1166445, 1, 1246429800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints852

#print axioms CongruentPoints852.on_curve
#print axioms CongruentPoints852.indep
#print axioms CongruentPoints852.count
