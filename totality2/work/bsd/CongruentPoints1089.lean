/-
  bsd/CongruentPoints1089.lean — T39 goal G894: points for congruent curves in 216601–216800 with Tunnell A = 2B
  (n = 216606, 216643, 216665, 216699, 216723, 216734, 216749, 216762, 216790, 216795), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1089
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (216606, true, 11711856, 7, 16945217640),
   (216643, false, 44100, 1, 44542470),
   (216665, true, 8894941969, 182, 495599962494447),
   (216699, false, 11215631, 20, 287847489097),
   (216723, true, 487227, 1, 304595460),
   (216734, true, 146800223486, 311, 55669384541070720),
   (216749, true, 34183164682288609, 255430, 5753820809203264120791273),
   (216762, true, 532350, 1, 354758040),
   (216790, false, 2391210, 23, 177300250800),
   (216795, false, 1725339, 31, 273649700016)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1089

#print axioms CongruentPoints1089.on_curve
#print axioms CongruentPoints1089.indep
#print axioms CongruentPoints1089.count
