/-
  bsd/CongruentPoints689.lean — T39 goal G840: points for congruent curves in 136601–136800 with Tunnell A = 2B
  (n = 136606, 136615, 136619, 136653, 136669, 136695, 136726, 136735, 136765, 136771, 136781, 136785, 136793), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints689
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (136606, true, 334562, 1, 176648736),
   (136615, true, 180225, 1, 49902300),
   (136619, true, 12682012, 9, 22060359874),
   (136653, true, 15184122815761, 5390, 57109477579678637009),
   (136669, true, 1867333, 1, 2544874332),
   (136695, false, 2025, 1, 6150600),
   (136726, true, 68226274, 7, 560819972280),
   (136735, true, 159235551986449, 26826, 1579806304632739923857),
   (136765, false, 66564, 5, 881967066),
   (136771, true, 63732257, 16, 425130590031),
   (136781, false, 49419, 1, 28352940),
   (136785, false, 1815, 8, 372955275),
   (136793, false, 118336, 5, 1175715288)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints689

#print axioms CongruentPoints689.on_curve
#print axioms CongruentPoints689.indep
#print axioms CongruentPoints689.count
