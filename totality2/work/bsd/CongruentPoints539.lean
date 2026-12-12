/-
  bsd/CongruentPoints539.lean — T39 goal G780: points for congruent curves in 106601–106800 with Tunnell A = 2B
  (n = 106655, 106658, 106711, 106761, 106777), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints539
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (106655, true, 34895809520, 157, 6500158656977700),
   (106658, true, 4973858, 1, 11090220960),
   (106711, true, 31508225, 16, 88128293505),
   (106761, true, 199963353, 7, 2826681958008),
   (106777, false, 946832, 3, 159938380)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 5 := rfl

end CongruentPoints539

#print axioms CongruentPoints539.on_curve
#print axioms CongruentPoints539.indep
#print axioms CongruentPoints539.count
