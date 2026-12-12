/-
  bsd/CongruentPoints700.lean — T39 goal G841: points for congruent curves in 138801–139000 with Tunnell A = 2B
  (n = 138827, 138841, 138846, 138855, 138882, 138886, 138890, 138935), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints700
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (138827, false, 780868127, 174, 115407491624425),
   (138841, true, 71136123621300721, 715691, 448455221835305110353720),
   (138846, true, 15203637, 7, 53015082219),
   (138855, true, 5659874144401, 187, 13465112968220321224),
   (138882, false, 319040078, 61, 7261495866800),
   (138886, true, 153164, 1, 25272060),
   (138890, true, 140524, 1, 8009868),
   (138935, true, 601065, 2, 177525075)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints700

#print axioms CongruentPoints700.on_curve
#print axioms CongruentPoints700.indep
#print axioms CongruentPoints700.count
