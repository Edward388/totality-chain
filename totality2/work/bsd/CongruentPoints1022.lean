/-
  bsd/CongruentPoints1022.lean — T39 goal G887: points for congruent curves in 203201–203400 with Tunnell A = 2B
  (n = 203205, 203255, 203262, 203273, 203286, 203322, 203335, 203343), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1022
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (203205, true, 214245, 1, 31422600),
   (203255, true, 406514632225, 987, 226363576974558400),
   (203262, true, 18617173104, 65, 2537511733473192),
   (203273, true, 6053744, 5, 8094374028),
   (203286, true, 286518, 1, 108076752),
   (203322, false, 4784694, 5, 3753214704),
   (203335, true, 7602749167125025, 80494, 652883102291019440966025),
   (203343, true, 1958887, 3, 977740120)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1022

#print axioms CongruentPoints1022.on_curve
#print axioms CongruentPoints1022.indep
#print axioms CongruentPoints1022.count
