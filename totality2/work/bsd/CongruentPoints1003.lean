/-
  bsd/CongruentPoints1003.lean — T39 goal G885: points for congruent curves in 199401–199600 with Tunnell A = 2B
  (n = 199470, 199478, 199509, 199526, 199537, 199543, 199545, 199553, 199563, 199565, 199571, 199578, 199579, 199591, 199595), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1003
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (199470, true, 972405, 1, 938503125),
   (199478, false, 191250, 1, 24796200),
   (199509, true, 1508043, 1, 1835635032),
   (199526, true, 14557816012, 1, 1756484571329796),
   (199537, false, 1368900, 17, 67450433310),
   (199543, true, 1213818276094729369, 203060, 1337274399780421633598494653),
   (199545, true, 40068636, 13, 136974632166),
   (199553, true, 54002788225, 511, 3295541947052160),
   (199563, true, 62082657, 8, 478701630225),
   (199565, true, 232354844, 19, 3367281921822),
   (199571, false, 171396, 1, 42325290),
   (199578, true, 469278, 1, 290952360),
   (199579, true, 28239829, 7, 140784147120),
   (199591, true, 130729792966369, 1104, 1494724345463798089775),
   (199595, true, 1987164, 1, 2787075438)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints1003

#print axioms CongruentPoints1003.on_curve
#print axioms CongruentPoints1003.indep
#print axioms CongruentPoints1003.count
