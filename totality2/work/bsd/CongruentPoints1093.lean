/-
  bsd/CongruentPoints1093.lean — T39 goal G894: points for congruent curves in 217401–217600 with Tunnell A = 2B
  (n = 217415, 217451, 217455, 217505, 217542, 217578), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1093
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (217415, false, 295700625, 133, 65937331746000),
   (217451, true, 295129933475, 391, 159311465392701180),
   (217455, false, 2238180, 13, 54877797450),
   (217505, false, 2562500, 9, 27902498750),
   (217542, true, 27781104, 5, 143594799192),
   (217578, true, 318828, 1, 131589900)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints1093

#print axioms CongruentPoints1093.on_curve
#print axioms CongruentPoints1093.indep
#print axioms CongruentPoints1093.count
