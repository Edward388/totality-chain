/-
  bsd/CongruentPoints33.lean — T39 goal G85: points for congruent curves in 6001–6200 with Tunnell A = 2B
  (n = 6001, 6006, 6010, 6014, 6015, 6045, 6051, 6054, 6055, 6058, 6065, 6083, 6086, 6090, 6095, 6106, 6110, 6118, 6135, 6141, 6143, 6149, 6198), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints33
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (6001, true, 124609, 4, 28037025),
   (6006, true, 21294, 1, 2981160),
   (6010, false, 114490, 7, 91806000),
   (6014, true, 7936, 1, 461280),
   (6015, true, 1540192692025, 12599, 1499853028139449100),
   (6045, true, 62400, 1, 15514200),
   (6051, true, 7203, 1, 331632),
   (6054, false, 507, 1, 135837),
   (6055, true, 18416500480, 783, 2447954982746000),
   (6058, true, 4264650, 23, 5810706720),
   (6065, true, 1471369, 7, 1747986372),
   (6083, false, 2630383, 32, 9157530375),
   (6086, true, 64082, 1, 16148664),
   (6090, true, 7350, 1, 352800),
   (6095, true, 70225, 1, 18539400),
   (6106, true, 299538, 7, 7854552),
   (6110, true, 2640625, 14, 3824364375),
   (6118, false, 612902, 17, 1298387040),
   (6135, true, 132540, 1, 48200850),
   (6141, false, 26922500, 731, 17026168509350),
   (6143, true, 5284780288225, 7153, 12127490665926404160),
   (6149, true, 2752387, 21, 782156584),
   (6198, true, 6498, 1, 157320)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 23 := rfl

end CongruentPoints33

#print axioms CongruentPoints33.on_curve
#print axioms CongruentPoints33.indep
#print axioms CongruentPoints33.count
