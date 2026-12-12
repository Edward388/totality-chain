/-
  bsd/CongruentPoints863.lean — T39 goal G871: points for congruent curves in 171401–171600 with Tunnell A = 2B
  (n = 171419, 171421, 171510, 171533, 171595), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints863
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (171419, true, 3047262364, 13, 168207418278990),
   (171421, false, 168100, 1, 13767390),
   (171510, true, 30436240779025, 9078, 148710060551685607975),
   (171533, false, 1845412, 19, 84083080530),
   (171595, true, 24076177225, 202, 3574314717905475)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 5 := rfl

end CongruentPoints863

#print axioms CongruentPoints863.on_curve
#print axioms CongruentPoints863.indep
#print axioms CongruentPoints863.count
