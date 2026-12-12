/-
  bsd/CongruentPoints1073.lean — T39 goal G892: points for congruent curves in 213401–213600 with Tunnell A = 2B
  (n = 213405, 213409, 213455, 213457, 213465, 213486, 213490, 213506, 213514, 213545, 213546, 213598), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1073
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (213405, false, 1915805, 3, 188609300),
   (213409, false, 3261636, 5, 7625161362),
   (213455, false, 213444, 1, 1001154),
   (213457, true, 100120696397089, 21580, 119474676254709083313),
   (213465, false, 212415, 1, 9746100),
   (213486, true, 78475264, 1, 695180483200),
   (213490, true, 216577285399225, 31382, 764708513765864678925),
   (213506, false, 18818, 1, 29174496),
   (213514, true, 319214, 1, 134069880),
   (213545, true, 2227221250968025, 100748, 24174365245977402224925),
   (213546, true, 247254, 1, 61971840),
   (213598, false, 22781475, 47, 2249453472855)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints1073

#print axioms CongruentPoints1073.on_curve
#print axioms CongruentPoints1073.indep
#print axioms CongruentPoints1073.count
