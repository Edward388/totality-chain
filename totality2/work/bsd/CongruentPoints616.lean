/-
  bsd/CongruentPoints616.lean — T39 goal G820: points for congruent curves in 122001–122200 with Tunnell A = 2B
  (n = 122081, 122111, 122169, 122174), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints616
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (122081, true, 3004615048868161, 39760, 164355978574464805314591),
   (122111, true, 294225409, 15, 5024796114952),
   (122169, true, 14737231609, 344, 347233894958195),
   (122174, true, 470125552, 61, 2597208612024)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 4 := rfl

end CongruentPoints616

#print axioms CongruentPoints616.on_curve
#print axioms CongruentPoints616.indep
#print axioms CongruentPoints616.count
