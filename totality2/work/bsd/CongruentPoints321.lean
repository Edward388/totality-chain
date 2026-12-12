/-
  bsd/CongruentPoints321.lean — T39 goal G397: points for congruent curves in 63001–63200 with Tunnell A = 2B
  (n = 63005, 63029, 63030, 63035, 63042, 63043, 63058, 63070, 63087, 63089, 63109, 63113, 63145, 63157), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints321
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (63005, true, 1099805, 1, 1151488800),
   (63029, true, 189412309480410025, 165718, 82431682488909072318646515),
   (63030, true, 75645, 1, 11503575),
   (63035, false, 929915, 17, 17544244200),
   (63042, true, 830053, 3, 551985245),
   (63043, false, 52900, 1, 7887390),
   (63058, true, 193714258, 1, 2696139493440),
   (63070, true, 196630, 1, 82584600),
   (63087, true, 161624100625, 1314, 48003751831329775),
   (63089, true, 3285238489, 174, 153202417574635),
   (63109, false, 1687887, 28, 64243055127),
   (63113, true, 35017653741702025, 613088, 4820074396629975591953445),
   (63145, true, 42341686688401, 17343, 246246423318510644276),
   (63157, true, 21592433, 16, 66502790025)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints321

#print axioms CongruentPoints321.on_curve
#print axioms CongruentPoints321.indep
#print axioms CongruentPoints321.count
