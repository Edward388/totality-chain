/-
  bsd/CongruentPoints92.lean — T39 goal G146: points for congruent curves in 17201–17400 with Tunnell A = 2B
  (n = 17202, 17205, 17227, 17255, 17259, 17266, 17277, 17283, 17290, 17295, 17301, 17311, 17355, 17366, 17381, 17391), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints92
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (17202, true, 44652, 1, 8707140),
   (17205, true, 44400, 1, 8624700),
   (17227, false, 476847, 8, 686449575),
   (17255, true, 3310268220, 409, 93241677779250),
   (17259, true, 9026457, 4, 27106450371),
   (17266, false, 18818, 67, 10632320544),
   (17277, true, 8675991025, 642, 461653397231455),
   (17283, true, 18965212, 19, 77994434350),
   (17290, true, 176890, 3, 35378000),
   (17295, true, 181038187275930625, 2640851, 57442753514737496098749500),
   (17301, true, 955900, 7, 431814790),
   (17311, true, 31423, 1, 4648728),
   (17355, false, 298116, 5, 172119402),
   (17366, true, 15872524, 25, 46141427268),
   (17381, true, 3319771, 3, 6041983220),
   (17391, true, 17457, 1, 200376)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints92

#print axioms CongruentPoints92.on_curve
#print axioms CongruentPoints92.indep
#print axioms CongruentPoints92.count
