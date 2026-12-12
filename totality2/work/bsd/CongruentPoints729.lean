/-
  bsd/CongruentPoints729.lean — T39 goal G844: points for congruent curves in 144601–144800 with Tunnell A = 2B
  (n = 144606, 144607, 144622, 144649, 144653, 144658, 144677, 144686, 144690, 144705, 144770, 144771), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints729
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (144606, false, 61347, 1, 32433687),
   (144607, true, 1116225, 1, 1169370840),
   (144622, true, 1539072, 1, 1900914240),
   (144649, false, 64365218071, 1039, 36094058477436960),
   (144653, true, 52865505625, 332, 11589093915264675),
   (144658, false, 5690999, 150, 7764590661499),
   (144677, false, 9477, 1, 14054040),
   (144686, true, 421362, 1, 256885776),
   (144690, true, 1376410, 3, 523035800),
   (144705, false, 28274895, 14, 11822810175),
   (144770, true, 1090445, 1, 1128610575),
   (144771, true, 2718177, 4, 2345010129)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints729

#print axioms CongruentPoints729.on_curve
#print axioms CongruentPoints729.indep
#print axioms CongruentPoints729.count
