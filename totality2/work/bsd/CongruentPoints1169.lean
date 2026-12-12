/-
  bsd/CongruentPoints1169.lean — T39 goal G902: points for congruent curves in 232601–232800 with Tunnell A = 2B
  (n = 232651, 232663, 232674, 232719, 232795), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1169
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (232651, true, 4873466853649, 1332, 10719971589168961145),
   (232663, true, 27068475625, 47, 4452638122686600),
   (232674, true, 15380976, 7, 40490419320),
   (232719, true, 46673629425048025, 372321, 7287040314812540150144540),
   (232795, true, 804005, 1, 690040800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 5 := rfl

end CongruentPoints1169

#print axioms CongruentPoints1169.on_curve
#print axioms CongruentPoints1169.indep
#print axioms CongruentPoints1169.count
