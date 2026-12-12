/-
  bsd/CongruentPoints1134.lean — T39 goal G898: points for congruent curves in 225601–225800 with Tunnell A = 2B
  (n = 225607, 225651, 225663, 225687, 225734, 225737, 225758, 225761, 225770, 225771, 225799), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1134
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (225607, true, 795522025, 41, 19723912868520),
   (225651, false, 219024, 1, 25405380),
   (225663, true, 74266881, 5, 638169595596),
   (225687, true, 448063, 1, 259097300),
   (225734, true, 1786284, 1, 2368263540),
   (225737, false, 136900, 1, 66410190),
   (225758, false, 191558, 1, 52287240),
   (225761, true, 67685827225, 78, 17605857120580405),
   (225770, false, 1218183230, 767, 4635483093364200),
   (225771, true, 1383123, 1, 1604821932),
   (225799, false, 7, 1, 597408)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints1134

#print axioms CongruentPoints1134.on_curve
#print axioms CongruentPoints1134.indep
#print axioms CongruentPoints1134.count
