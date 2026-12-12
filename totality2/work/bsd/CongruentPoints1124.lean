/-
  bsd/CongruentPoints1124.lean — T39 goal G897: points for congruent curves in 223601–223800 with Tunnell A = 2B
  (n = 223602, 223682, 223727, 223746, 223797), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1124
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (223602, true, 27838449, 10, 87496245207),
   (223682, false, 121250, 7, 3816290400),
   (223727, true, 555025, 1, 378412320),
   (223746, true, 140624361, 22, 1063823290965),
   (223797, false, 61347, 1, 53307540)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 5 := rfl

end CongruentPoints1124

#print axioms CongruentPoints1124.on_curve
#print axioms CongruentPoints1124.indep
#print axioms CongruentPoints1124.count
