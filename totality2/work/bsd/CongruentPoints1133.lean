/-
  bsd/CongruentPoints1133.lean — T39 goal G898: points for congruent curves in 225401–225600 with Tunnell A = 2B
  (n = 225429, 225435, 225454, 225467, 225511, 225519, 225530, 225535, 225545, 225582, 225593), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1133
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (225429, false, 1193585703, 146, 160810148218581),
   (225435, true, 7819260, 1, 21855860550),
   (225454, true, 165646558009, 752, 43041297579844755),
   (225467, false, 332145275, 47, 6763849175160),
   (225511, true, 294103327804, 933, 118766751499872190),
   (225519, false, 176967, 1, 58806468),
   (225530, true, 222967280, 31, 781711349400),
   (225535, false, 9572015, 7, 17088088200),
   (225545, true, 103028956, 21, 272666132054),
   (225582, false, 20459082, 43, 1884349023480),
   (225593, true, 2664380437849, 1880, 4149742953329961507)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints1133

#print axioms CongruentPoints1133.on_curve
#print axioms CongruentPoints1133.indep
#print axioms CongruentPoints1133.count
