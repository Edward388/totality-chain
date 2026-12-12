/-
  bsd/CongruentPoints588.lean — T39 goal G797: points for congruent curves in 116401–116600 with Tunnell A = 2B
  (n = 116405, 116410, 116439, 116446, 116466, 116499, 116535, 116549, 116590, 116591), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints588
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (116405, true, 2839225, 2, 4719322725),
   (116410, false, 5372890, 47, 595929879600),
   (116439, true, 1100401, 3, 352128320),
   (116446, false, 159975, 2, 174966435),
   (116466, false, 130921367, 34, 359306514197),
   (116499, true, 8537907, 1, 24945183144),
   (116535, true, 113754941040, 383, 37931106697298100),
   (116549, true, 285596649156025, 47762, 1762525415184764491035),
   (116590, true, 8408890, 3, 24193577800),
   (116591, false, 77841, 1, 24217200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints588

#print axioms CongruentPoints588.on_curve
#print axioms CongruentPoints588.indep
#print axioms CongruentPoints588.count
