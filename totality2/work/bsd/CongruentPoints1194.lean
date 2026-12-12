/-
  bsd/CongruentPoints1194.lean — T39 goal G904: points for congruent curves in 237601–237800 with Tunnell A = 2B
  (n = 237629, 237653, 237655, 237666, 237677, 237705, 237770, 237790), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1194
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (237629, false, 113627, 1, 70350468),
   (237653, false, 524176, 5, 4284745668),
   (237655, true, 2146225, 2, 2818974975),
   (237666, true, 4342330668, 77, 270658525298148),
   (237677, true, 126045667, 23, 99909230520),
   (237705, false, 171396, 1, 68187042),
   (237770, false, 4426955, 19, 180359254725),
   (237790, true, 7077294, 5, 10216467072)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1194

#print axioms CongruentPoints1194.on_curve
#print axioms CongruentPoints1194.indep
#print axioms CongruentPoints1194.count
