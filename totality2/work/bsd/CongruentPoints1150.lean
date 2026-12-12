/-
  bsd/CongruentPoints1150.lean — T39 goal G900: points for congruent curves in 228801–229000 with Tunnell A = 2B
  (n = 228806, 228810, 228818, 228833, 228854, 228866, 228893, 228938, 228990, 228993), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1150
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (228806, true, 112343746, 21, 523521856360),
   (228810, true, 3153750, 1, 5585922000),
   (228818, false, 5409502, 19, 191709114240),
   (228833, true, 6095279, 5, 5193177708),
   (228854, true, 70241161, 4, 587890734555),
   (228866, true, 2143018, 3, 865779272),
   (228893, false, 106875, 1, 66171300),
   (228938, true, 39577754242312225, 399404, 3034201075659627259329615),
   (228990, false, 85731, 1, 62171703),
   (228993, false, 268852223, 308, 356161680798335)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1150

#print axioms CongruentPoints1150.on_curve
#print axioms CongruentPoints1150.indep
#print axioms CongruentPoints1150.count
