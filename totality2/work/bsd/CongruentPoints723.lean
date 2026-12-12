/-
  bsd/CongruentPoints723.lean — T39 goal G843: points for congruent curves in 143401–143600 with Tunnell A = 2B
  (n = 143417, 143418, 143426, 143463, 143474, 143526, 143553, 143583, 143590, 143594), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints723
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (143417, true, 6866857779961, 6630, 7133847316974583291),
   (143418, true, 2773650, 1, 4613134680),
   (143426, false, 108578, 1, 30879024),
   (143463, false, 3048516, 5, 3299002398),
   (143474, true, 47687378, 17, 162659449008),
   (143526, true, 9510486, 5, 27161948016),
   (143553, true, 15904488769, 290, 1305742156071353),
   (143583, true, 18505120623, 59, 2516398467131340),
   (143590, true, 299290, 1, 143659200),
   (143594, true, 1818796914, 91, 58693342006200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints723

#print axioms CongruentPoints723.on_curve
#print axioms CongruentPoints723.indep
#print axioms CongruentPoints723.count
