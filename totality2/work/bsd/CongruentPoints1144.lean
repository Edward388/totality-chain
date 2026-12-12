/-
  bsd/CongruentPoints1144.lean — T39 goal G899: points for congruent curves in 227601–227800 with Tunnell A = 2B
  (n = 227661, 227695, 227715, 227755, 227766, 227786), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1144
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (227661, true, 627452401, 22, 15472804748255),
   (227695, true, 319225, 1, 126413100),
   (227715, false, 10408335, 8, 32910518025),
   (227755, true, 1221025, 2, 898348425),
   (227766, true, 300237, 1, 107184609),
   (227786, false, 24336, 5, 888357288)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints1144

#print axioms CongruentPoints1144.on_curve
#print axioms CongruentPoints1144.indep
#print axioms CongruentPoints1144.count
