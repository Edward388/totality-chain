/-
  bsd/CongruentPoints912.lean — T39 goal G876: points for congruent curves in 181201–181400 with Tunnell A = 2B
  (n = 181226, 181254, 181279, 181335, 181365, 181390), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints912
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (181226, true, 1366542, 1, 1583366664),
   (181254, true, 322088358, 31, 4862245852368),
   (181279, true, 18552688, 9, 48844315828),
   (181335, true, 9489865, 1, 29228784200),
   (181365, true, 341699106861025, 11198, 6302338367611003381225),
   (181390, true, 96771565, 23, 123383745375)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints912

#print axioms CongruentPoints912.on_curve
#print axioms CongruentPoints912.indep
#print axioms CongruentPoints912.count
