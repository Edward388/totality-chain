/-
  bsd/CongruentPoints1118.lean — T39 goal G897: points for congruent curves in 222401–222600 with Tunnell A = 2B
  (n = 222406, 222433, 222437, 222466, 222469, 222495, 222555, 222562, 222566, 222585, 222586), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1118
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (222406, false, 2793556, 7, 17606060340),
   (222433, true, 124541694030625, 18213, 1119690047894266263700),
   (222437, true, 1413544474680835225, 2209082, 1076482159961858752652016885),
   (222466, true, 3575733503521, 3212, 5184844079008862385),
   (222469, true, 338799877, 1, 6236124433344),
   (222495, false, 222180, 1, 5578650),
   (222555, true, 71395644, 11, 558706612122),
   (222562, true, 504439857, 44, 5891218428585),
   (222566, false, 51984, 1, 49341480),
   (222585, false, 263099375, 37, 2493520568000),
   (222586, true, 2162342, 1, 3162812016)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints1118

#print axioms CongruentPoints1118.on_curve
#print axioms CongruentPoints1118.indep
#print axioms CongruentPoints1118.count
