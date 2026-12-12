/-
  bsd/CongruentPoints193.lean — T39 goal G258: points for congruent curves in 37401–37600 with Tunnell A = 2B
  (n = 37403, 37411, 37417, 37443, 37445, 37455, 37470, 37471, 37474, 37481, 37497, 37505, 37513, 37522, 37577, 37590), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints193
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (37403, true, 896703025, 124, 20601779069655),
   (37411, true, 10920611, 1, 36088419120),
   (37417, false, 183872, 3, 120975400),
   (37443, false, 20292069, 55, 501966995796),
   (37445, false, 963605, 7, 1532724600),
   (37455, true, 45345520, 27, 243788851900),
   (37470, true, 15913570201, 442, 1782477265052899),
   (37471, true, 1478862727225, 3111, 1743509392264673020),
   (37474, false, 30976, 1, 3711840),
   (37481, false, 1936, 5, 41229012),
   (37497, true, 100572, 1, 29594790),
   (37505, true, 41485949761, 545, 8139563087129616),
   (37513, false, 139167, 4, 217806225),
   (37522, true, 4169833, 6, 8055716075),
   (37577, false, 94864, 5, 287863884),
   (37590, true, 672861, 1, 551073159)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints193

#print axioms CongruentPoints193.on_curve
#print axioms CongruentPoints193.indep
#print axioms CongruentPoints193.count
