/-
  bsd/CongruentPoints784.lean — T39 goal G851: points for congruent curves in 155601–155800 with Tunnell A = 2B
  (n = 155614, 155617, 155618, 155630, 155641, 155685, 155694, 155701, 155730), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints784
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (155614, false, 19678329350, 689, 9988467561098040),
   (155617, true, 1566103, 3, 877017680),
   (155618, false, 7650, 1, 13594560),
   (155630, true, 887682394, 75, 4381039655272),
   (155641, false, 644364527, 423, 706731215587172),
   (155685, false, 244731, 59, 268099029828),
   (155694, true, 565068, 1, 408325428),
   (155701, true, 28850041609, 230, 4696315976928477),
   (155730, true, 5419404, 1, 12610953108)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints784

#print axioms CongruentPoints784.on_curve
#print axioms CongruentPoints784.indep
#print axioms CongruentPoints784.count
