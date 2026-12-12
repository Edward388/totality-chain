/-
  bsd/CongruentPoints1023.lean — T39 goal G887: points for congruent curves in 203401–203600 with Tunnell A = 2B
  (n = 203406, 203415, 203434, 203515, 203541, 203574), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1023
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (203406, false, 3226607, 4, 763684487),
   (203415, true, 23311359, 1, 112547241252),
   (203434, true, 209484, 1, 22876260),
   (203515, true, 204525, 1, 9180900),
   (203541, true, 3647518576, 17, 220262105231740),
   (203574, true, 17575222, 1, 73675330624)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints1023

#print axioms CongruentPoints1023.on_curve
#print axioms CongruentPoints1023.indep
#print axioms CongruentPoints1023.count
