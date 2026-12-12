/-
  bsd/CongruentPoints444.lean — T39 goal G669: points for congruent curves in 87601–87800 with Tunnell A = 2B
  (n = 87601, 87614, 87630, 87666, 87670, 87702, 87703, 87730, 87731, 87783, 87785), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints444
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (87601, false, 2076481, 41, 212176644240),
   (87614, false, 18106775, 54, 1084396504555),
   (87630, true, 96774, 1, 12774168),
   (87666, true, 191634, 1, 74597040),
   (87670, false, 539, 1, 2035341),
   (87702, true, 144150, 1, 43434720),
   (87703, true, 907137, 2, 796768665),
   (87730, false, 19220, 23, 6433991100),
   (87731, true, 659583100, 69, 13110259662170),
   (87783, true, 3239049160896025, 180197, 87554323143323468277580),
   (87785, true, 1590121, 1, 2002084656)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints444

#print axioms CongruentPoints444.on_curve
#print axioms CongruentPoints444.indep
#print axioms CongruentPoints444.count
