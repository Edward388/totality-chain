/-
  bsd/CongruentPoints153.lean — T39 goal G214: points for congruent curves in 29401–29600 with Tunnell A = 2B
  (n = 29431, 29437, 29438, 29455, 29465, 29469, 29523, 29526, 29535, 29559, 29585), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints153
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (29431, false, 2989441, 17, 13767854100),
   (29437, true, 153858513116400625, 1962114, 40818157206562925671815775),
   (29438, false, 67308551, 270, 17597753661293),
   (29455, true, 3171961, 3, 5629498784),
   (29465, true, 4402071, 11, 5417482044),
   (29469, true, 1968219, 7, 1876368780),
   (29523, false, 14400, 1, 3092760),
   (29526, true, 87024, 1, 24149160),
   (29535, true, 3962940, 11, 3409477650),
   (29559, true, 54108, 1, 10542042),
   (29585, false, 10816, 1, 2863848)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints153

#print axioms CongruentPoints153.on_curve
#print axioms CongruentPoints153.indep
#print axioms CongruentPoints153.count
