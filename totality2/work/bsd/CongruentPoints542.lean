/-
  bsd/CongruentPoints542.lean — T39 goal G780: points for congruent curves in 107201–107400 with Tunnell A = 2B
  (n = 107205, 107211, 107229, 107233, 107239, 107270, 107291, 107295, 107322, 107329, 107355, 107365, 107382), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints542
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (107205, true, 24777755625, 328, 3451953591268875),
   (107211, true, 183027, 1, 63462204),
   (107229, false, 507, 1, 2414412),
   (107233, true, 3356901874225, 1609, 6129397118485970160),
   (107239, true, 52706609531798401, 681430, 3965384972959321049978649),
   (107270, true, 123930, 1, 21848400),
   (107291, false, 96100, 1, 14789790),
   (107295, true, 473031, 1, 316857996),
   (107322, true, 33596250, 1, 194730505200),
   (107329, false, 68121, 1, 21647340),
   (107355, false, 2705295, 8, 10387938825),
   (107365, true, 1441525, 3, 1284336100),
   (107382, false, 2500707, 7, 7320895065)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints542

#print axioms CongruentPoints542.on_curve
#print axioms CongruentPoints542.indep
#print axioms CongruentPoints542.count
