/-
  bsd/CongruentPoints359.lean — T39 goal G505: points for congruent curves in 70601–70800 with Tunnell A = 2B
  (n = 70615, 70626, 70629, 70637, 70645, 70673, 70679, 70698, 70710, 70735, 70738, 70754, 70766, 70774, 70782), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints359
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (70615, true, 524490263089, 2390, 242791838701098687),
   (70626, false, 186687902, 129, 15854510781152),
   (70629, true, 291350761, 54, 3517545638035),
   (70637, false, 18529903, 184, 10294172184135),
   (70645, true, 496783600, 29, 10993162358100),
   (70673, true, 258985851187575625, 1708518, 79681292926747759305894275),
   (70679, true, 169368370416, 1525, 16803953659799964),
   (70698, true, 1441602, 1, 1728801720),
   (70710, true, 6916707473895025, 290136, 292991226373798392041225),
   (70735, true, 491520960, 83, 1426150341000),
   (70738, true, 99634473, 2, 994518097995),
   (70754, false, 69696, 1, 3218160),
   (70766, true, 1791435018025, 3592, 2062929169587649365),
   (70774, true, 176418, 1, 67875192),
   (70782, false, 86903, 14, 4089665285)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints359

#print axioms CongruentPoints359.on_curve
#print axioms CongruentPoints359.indep
#print axioms CongruentPoints359.count
