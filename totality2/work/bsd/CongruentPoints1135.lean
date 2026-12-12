/-
  bsd/CongruentPoints1135.lean — T39 goal G898: points for congruent curves in 225801–226000 with Tunnell A = 2B
  (n = 225803, 225811, 225861, 225901, 225903, 225906, 225913, 225951, 225971), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1135
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (225803, true, 418217009809, 1110, 201934821312934127),
   (225811, false, 832710911, 120, 90703847368063),
   (225861, true, 161547100, 1, 2053280699470),
   (225901, false, 219024, 1, 25887420),
   (225903, true, 110060845212, 73, 36510962741869050),
   (225906, true, 1762122, 1, 2319825816),
   (225913, true, 496621225, 41, 7131728243640),
   (225951, true, 855393, 1, 763031808),
   (225971, true, 1485100369, 80, 13010847719847)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints1135

#print axioms CongruentPoints1135.on_curve
#print axioms CongruentPoints1135.indep
#print axioms CongruentPoints1135.count
