/-
  bsd/CongruentPoints949.lean — T39 goal G880: points for congruent curves in 188601–188800 with Tunnell A = 2B
  (n = 188615, 188706, 188727, 188742, 188778, 188786, 188790), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints949
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (188615, true, 37015505135, 191, 6997439499911700),
   (188706, true, 4741926, 5, 1043522424),
   (188727, false, 38148, 1, 36100350),
   (188742, true, 1723692, 1, 2249418060),
   (188778, true, 2196150, 1, 3242519280),
   (188786, true, 1979650, 3, 1429447040),
   (188790, true, 739112850, 59, 9195549337800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints949

#print axioms CongruentPoints949.on_curve
#print axioms CongruentPoints949.indep
#print axioms CongruentPoints949.count
