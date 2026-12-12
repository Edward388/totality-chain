/-
  bsd/CongruentPoints697.lean — T39 goal G841: points for congruent curves in 138201–138400 with Tunnell A = 2B
  (n = 138201, 138210, 138230, 138274, 138345, 138346, 138379, 138381, 138383, 138385, 138390, 138395), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints697
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (138201, false, 60543, 1, 30568356),
   (138210, true, 18769666, 9, 65270136736),
   (138230, false, 33764180, 209, 35084572853100),
   (138274, false, 198868703, 84, 13470007504591),
   (138345, true, 57912462105, 509, 10946706676670700),
   (138346, false, 976144, 5, 3278225496),
   (138379, false, 3407716, 5, 1100561202),
   (138381, true, 309744, 1, 154226700),
   (138383, true, 328674036601, 1520, 43682717507730099),
   (138385, false, 3185, 1, 7807800),
   (138390, false, 16634100, 11, 7853724900),
   (138395, true, 1974025, 2, 2662215075)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints697

#print axioms CongruentPoints697.on_curve
#print axioms CongruentPoints697.indep
#print axioms CongruentPoints697.count
