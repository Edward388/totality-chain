/-
  bsd/CongruentPoints503.lean — T39 goal G763: points for congruent curves in 99401–99600 with Tunnell A = 2B
  (n = 99426, 99435, 99442, 99533, 99534, 99535), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints503
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (99426, true, 33655993, 2, 195237523187),
   (99435, false, 33286701, 31, 516782299068),
   (99442, true, 126350, 1, 27706560),
   (99533, true, 167912171, 25, 2020990890156),
   (99534, false, 1997574, 5, 2097099576),
   (99535, true, 873774977299225, 222, 25828513089440204881675)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints503

#print axioms CongruentPoints503.on_curve
#print axioms CongruentPoints503.indep
#print axioms CongruentPoints503.count
