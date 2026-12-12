/-
  bsd/CongruentPoints1024.lean — T39 goal G887: points for congruent curves in 203601–203800 with Tunnell A = 2B
  (n = 203619, 203631, 203658, 203671, 203681, 203682, 203705, 203709, 203718, 203721, 203729, 203730, 203734), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1024
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (203619, true, 291525, 1, 112645260),
   (203631, false, 779607, 7, 8783106228),
   (203658, true, 86816496, 5, 807523637544),
   (203671, true, 1175517829369, 2035, 887757012901124028),
   (203681, true, 5829281118373441, 60881, 441315829261732959774240),
   (203682, true, 6492008329, 20, 523039394146267),
   (203705, true, 279900, 1, 101557050),
   (203709, false, 111012, 1, 56908962),
   (203718, false, 19190475, 11, 67772336805),
   (203721, true, 981225, 2, 541439955),
   (203729, true, 49847680763521, 3143, 351652081104183492480),
   (203730, true, 33548762380, 403, 1015377594345100),
   (203734, false, 144566, 1, 54582480)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints1024

#print axioms CongruentPoints1024.on_curve
#print axioms CongruentPoints1024.indep
#print axioms CongruentPoints1024.count
