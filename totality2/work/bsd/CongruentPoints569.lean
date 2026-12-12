/-
  bsd/CongruentPoints569.lean — T39 goal G784: points for congruent curves in 112601–112800 with Tunnell A = 2B
  (n = 112609, 112654, 112665, 112690, 112751, 112790), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints569
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (112609, false, 5887, 1, 8628312),
   (112654, false, 27035775, 16, 52198132545),
   (112665, true, 543900, 1, 392423850),
   (112690, true, 147500, 1, 36550500),
   (112751, true, 392676113, 49, 5636539261128),
   (112790, true, 146410, 1, 35719200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints569

#print axioms CongruentPoints569.on_curve
#print axioms CongruentPoints569.indep
#print axioms CongruentPoints569.count
