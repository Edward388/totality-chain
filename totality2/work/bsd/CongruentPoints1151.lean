/-
  bsd/CongruentPoints1151.lean — T39 goal G900: points for congruent curves in 229001–229200 with Tunnell A = 2B
  (n = 229021, 229058, 229071, 229130, 229154, 229162, 229163, 229179, 229190), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1151
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (229021, false, 25397631, 20, 443572940097),
   (229058, true, 1362808977710445409, 912660, 1575266802160573864771090577),
   (229071, true, 514036240284, 1135, 301765890721689702),
   (229130, false, 2035220, 3, 474065900),
   (229154, true, 103986008206609, 20352, 433111661270411846905),
   (229162, true, 9073186181929, 540, 27329265205647781717),
   (229163, false, 128317475, 173, 77678993140320),
   (229179, false, 4212324525, 649, 6259090578686820),
   (229190, true, 2840890, 1, 4772695200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints1151

#print axioms CongruentPoints1151.on_curve
#print axioms CongruentPoints1151.indep
#print axioms CongruentPoints1151.count
