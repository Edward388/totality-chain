/-
  bsd/CongruentPoints257.lean — T39 goal G329: points for congruent curves in 50201–50400 with Tunnell A = 2B
  (n = 50235, 50239, 50249, 50251, 50266, 50279, 50334, 50343, 50347, 50369, 50374, 50386, 50395), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints257
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (50235, false, 41616, 13, 1731881052),
   (50239, true, 1143558613129, 3108, 1107313983379277605),
   (50249, true, 29569895273574049, 410990, 4870835790503396392843593),
   (50251, true, 97876999609, 990, 26461974393683227),
   (50266, true, 61525625, 2, 482593793325),
   (50279, true, 76729, 1, 16054920),
   (50334, false, 34347, 1, 6819003),
   (50343, false, 915849, 5, 826147476),
   (50347, true, 203228, 1, 88760910),
   (50369, true, 58081, 1, 6969720),
   (50374, true, 698536258, 117, 2948621335912),
   (50386, true, 53802, 1, 4375896),
   (50395, true, 129605, 1, 42987000)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints257

#print axioms CongruentPoints257.on_curve
#print axioms CongruentPoints257.indep
#print axioms CongruentPoints257.count
