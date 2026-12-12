/-
  bsd/CongruentPoints389.lean — T39 goal G596: points for congruent curves in 76601–76800 with Tunnell A = 2B
  (n = 76601, 76615, 76622, 76629, 76638, 76642, 76647, 76670, 76713, 76727, 76738, 76741, 76755, 76758), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints389
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (76601, true, 85849, 1, 11356680),
   (76615, true, 477799, 1, 325995432),
   (76622, true, 8779336972, 43, 822500220926580),
   (76629, true, 974283, 1, 958694472),
   (76638, true, 33484751598, 611, 3183491077508880),
   (76642, true, 918472844141872321, 2045740, 824817085531492279212718881),
   (76647, true, 5607763225, 177, 379489608541160),
   (76670, true, 7168645, 3, 19104438925),
   (76713, true, 117975, 1, 30785040),
   (76727, true, 49968382023, 551, 9881737321878240),
   (76738, false, 24786, 5, 302007312),
   (76741, false, 18259, 1, 10071900),
   (76755, true, 151725, 1, 50979600),
   (76758, false, 374978, 3, 355285160)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints389

#print axioms CongruentPoints389.on_curve
#print axioms CongruentPoints389.indep
#print axioms CongruentPoints389.count
