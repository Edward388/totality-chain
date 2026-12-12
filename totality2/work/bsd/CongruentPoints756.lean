/-
  bsd/CongruentPoints756.lean — T39 goal G847: points for congruent curves in 150001–150200 with Tunnell A = 2B
  (n = 150033, 150045, 150065, 150079, 150094, 150095, 150126, 150186, 150198), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints756
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (150033, false, 975, 1, 4684680),
   (150045, true, 50334268609, 234, 11141195083599673),
   (150065, false, 1225, 1, 5252100),
   (150079, false, 2747583, 56, 780124632351),
   (150094, true, 572630958, 23, 13570526986848),
   (150095, true, 34907831641225, 3498, 205959776714425117475),
   (150126, false, 4359942, 19, 112795958088),
   (150186, true, 4961388, 1, 11046017268),
   (150198, true, 534252, 1, 374748660)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints756

#print axioms CongruentPoints756.on_curve
#print axioms CongruentPoints756.indep
#print axioms CongruentPoints756.count
