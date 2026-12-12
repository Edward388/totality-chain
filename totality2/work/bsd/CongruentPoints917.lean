/-
  bsd/CongruentPoints917.lean — T39 goal G877: points for congruent curves in 182201–182400 with Tunnell A = 2B
  (n = 182210, 182343, 182357, 182381, 182390), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints917
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (182210, true, 124813850, 1, 1394420332200),
   (182343, true, 11904393, 7, 27142016040),
   (182357, true, 1703125, 1, 2209866000),
   (182381, false, 661229, 3, 1221653420),
   (182390, true, 5453461, 5, 6985883541)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 5 := rfl

end CongruentPoints917

#print axioms CongruentPoints917.on_curve
#print axioms CongruentPoints917.indep
#print axioms CongruentPoints917.count
