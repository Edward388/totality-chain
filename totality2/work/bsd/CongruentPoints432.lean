/-
  bsd/CongruentPoints432.lean — T39 goal G653: points for congruent curves in 85201–85400 with Tunnell A = 2B
  (n = 85210, 85215, 85226, 85251, 85254, 85295, 85314, 85318, 85321, 85386), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints432
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (85210, true, 3260410, 1, 5885182800),
   (85215, true, 86151, 1, 3717324),
   (85226, true, 17183574, 7, 69095650800),
   (85251, true, 98283, 1, 15332148),
   (85254, false, 83667, 1, 4735953),
   (85295, true, 674498502689881, 77423, 11425377201451675269396),
   (85314, true, 3187225, 2, 5657379805),
   (85318, true, 62751389, 5, 496802746713),
   (85321, true, 177555625, 4, 2365858773525),
   (85386, true, 1282288, 3, 1162394072)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints432

#print axioms CongruentPoints432.on_curve
#print axioms CongruentPoints432.indep
#print axioms CongruentPoints432.count
