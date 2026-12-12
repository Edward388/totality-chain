/-
  bsd/CongruentPoints53.lean — T39 goal G107: points for congruent curves in 9801–10000 with Tunnell A = 2B
  (n = 9807, 9809, 9831, 9841, 9847, 9867, 9870, 9878, 9885, 9894, 9911, 9919, 9942, 9951, 9966, 9982, 9991), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints53
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (9807, true, 10214848, 31, 12591618200),
   (9809, false, 48841, 5, 53108952),
   (9831, true, 36637926298150321, 289435, 7011106718211954391380256),
   (9841, true, 573049, 6, 340964155),
   (9847, true, 448320024197761, 204270, 3797687005389674857241),
   (9867, true, 85683, 1, 24913980),
   (9870, true, 14406, 1, 1259496),
   (9878, false, 193600, 13, 729571920),
   (9885, true, 346560, 1, 203934600),
   (9894, false, 1058, 1, 319976),
   (9911, true, 2362369, 14, 2066258265),
   (9919, true, 11881, 1, 712860),
   (9942, false, 688323, 13, 1271637225),
   (9951, true, 8872975, 11, 26185923820),
   (9966, false, 43923, 7, 101929311),
   (9982, true, 18818, 1, 2188320),
   (9991, true, 176520697, 113, 1620913796664)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints53

#print axioms CongruentPoints53.on_curve
#print axioms CongruentPoints53.indep
#print axioms CongruentPoints53.count
