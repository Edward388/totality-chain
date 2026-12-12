/-
  bsd/CongruentPoints859.lean — T39 goal G871: points for congruent curves in 170601–170800 with Tunnell A = 2B
  (n = 170601, 170605, 170630, 170646, 170671, 170674, 170710, 170754, 170779, 170794), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints859
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (170601, false, 81225, 1, 42756840),
   (170605, true, 8268805055809, 5130, 19966958873967887623),
   (170630, false, 119447554, 47, 3907129819944),
   (170646, false, 94317972, 97, 15566328746892),
   (170671, true, 16037942881, 233, 1657812672317760),
   (170674, true, 99758953, 16, 895735638987),
   (170710, true, 1576090, 3, 441305200),
   (170754, true, 1835829, 1, 2476632555),
   (170779, true, 14588476, 9, 17697458870),
   (170794, true, 516906, 1, 350762880)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints859

#print axioms CongruentPoints859.on_curve
#print axioms CongruentPoints859.indep
#print axioms CongruentPoints859.count
