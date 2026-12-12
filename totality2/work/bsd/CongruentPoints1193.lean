/-
  bsd/CongruentPoints1193.lean — T39 goal G904: points for congruent curves in 237401–237600 with Tunnell A = 2B
  (n = 237466, 237473, 237490, 237515, 237534, 237541, 237566), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1193
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (237466, false, 62234, 1, 57169440),
   (237473, true, 2500905030625, 2926, 2303106232917126825),
   (237490, true, 1774190, 1, 2341930800),
   (237515, true, 333645064256549929, 900306, 157401073529779835232503117),
   (237534, true, 2187948, 1, 3217221252),
   (237541, true, 2193761, 2, 2928670935),
   (237566, false, 2834062, 179, 12814303053552)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints1193

#print axioms CongruentPoints1193.on_curve
#print axioms CongruentPoints1193.indep
#print axioms CongruentPoints1193.count
