/-
  bsd/CongruentPoints1170.lean — T39 goal G902: points for congruent curves in 232801–233000 with Tunnell A = 2B
  (n = 232805, 232806, 232810, 232815, 232837, 232841, 232862, 232883, 232914, 232915, 232958, 232981, 232991), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1170
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (232805, false, 6171605, 7, 23833616400),
   (232806, true, 112445298, 1, 1192369939992),
   (232810, false, 7781031, 10, 61206692547),
   (232815, false, 5098335, 8, 31613043825),
   (232837, true, 77633963, 7, 676607069160),
   (232841, false, 3814209, 5, 8587903464),
   (232862, false, 218750, 1, 37338000),
   (232883, false, 9192210692, 1501, 50297048061952230),
   (232914, false, 156816, 5, 2305012248),
   (232915, true, 163813985, 22, 1521237420375),
   (232958, false, 1615702, 13, 50001028440),
   (232981, true, 329427, 1, 133674156),
   (232991, true, 59467991, 7, 450060184860)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints1170

#print axioms CongruentPoints1170.on_curve
#print axioms CongruentPoints1170.indep
#print axioms CongruentPoints1170.count
