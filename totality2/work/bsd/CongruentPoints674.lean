/-
  bsd/CongruentPoints674.lean — T39 goal G837: points for congruent curves in 133601–133800 with Tunnell A = 2B
  (n = 133654, 133694, 133714, 133729, 133791), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints674
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (133654, true, 10807505025529, 8632, 13801714124471762445),
   (133694, true, 233398, 1, 92425608),
   (133714, true, 2251214, 1, 3371768400),
   (133729, true, 737719921, 74, 2424396699615),
   (133791, true, 4921711191049, 4942, 8165096942857927325)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 5 := rfl

end CongruentPoints674

#print axioms CongruentPoints674.on_curve
#print axioms CongruentPoints674.indep
#print axioms CongruentPoints674.count
