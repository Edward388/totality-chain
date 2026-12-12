/-
  bsd/CongruentPoints1048.lean — T39 goal G890: points for congruent curves in 208401–208600 with Tunnell A = 2B
  (n = 208455, 208505, 208514, 208579, 208590), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1048
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (208455, true, 1142761, 2, 835358291),
   (208505, true, 254320, 1, 73434900),
   (208514, false, 166464, 1, 51232560),
   (208579, false, 2236557923, 113, 68389524180384),
   (208590, true, 230640, 1, 47262600)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 5 := rfl

end CongruentPoints1048

#print axioms CongruentPoints1048.on_curve
#print axioms CongruentPoints1048.indep
#print axioms CongruentPoints1048.count
