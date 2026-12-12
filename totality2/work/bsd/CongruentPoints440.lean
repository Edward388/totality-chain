/-
  bsd/CongruentPoints440.lean — T39 goal G664: points for congruent curves in 86801–87000 with Tunnell A = 2B
  (n = 86801, 86835, 86845, 86853, 86865, 86870, 86879, 86899, 86905, 86919, 86946, 86955, 86970, 86979), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints440
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (86801, true, 567567, 1, 422558136),
   (86835, false, 557949, 11, 7837259724),
   (86845, true, 128709025, 38, 328771122825),
   (86853, true, 454597, 1, 300860560),
   (86865, false, 52215, 2, 78495075),
   (86870, true, 1540081, 2, 1861957929),
   (86879, false, 239121, 5, 1055639508),
   (86899, true, 7473419400021481, 114912, 638408219016722221767925),
   (86905, true, 65364975, 11, 521583449400),
   (86919, false, 7285749252, 643, 3003721914929742),
   (86946, true, 619458, 1, 482722128),
   (86955, false, 1093455, 4, 899541225),
   (86970, true, 11636586, 11, 16942869216),
   (86979, true, 42561724, 13, 260584155190)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints440

#print axioms CongruentPoints440.on_curve
#print axioms CongruentPoints440.indep
#print axioms CongruentPoints440.count
