/-
  bsd/CongruentPoints857.lean — T39 goal G871: points for congruent curves in 170201–170400 with Tunnell A = 2B
  (n = 170254, 170255, 170306, 170321, 170339, 170346, 170374, 170391), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints857
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (170254, false, 200704, 65, 322256758656),
   (170255, true, 40443405597169, 1551, 257187174891697993672),
   (170306, false, 4418, 1, 11316096),
   (170321, false, 144400, 1, 34321980),
   (170339, true, 249993000049, 1146, 55790824170026465),
   (170346, true, 174262, 1, 15335056),
   (170374, true, 551169529, 52, 7103543532045),
   (170391, true, 4213178281, 46, 272469990198835)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints857

#print axioms CongruentPoints857.on_curve
#print axioms CongruentPoints857.indep
#print axioms CongruentPoints857.count
