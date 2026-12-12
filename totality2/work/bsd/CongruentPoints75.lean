/-
  bsd/CongruentPoints75.lean — T39 goal G87: points for analytic-rank-1 congruent curves in 1001–1200 that had none
  (n = 1199), found by the C quartic search bsd_quartic.c (box 10⁵, Kamiak a2_quart6 31936255;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints75
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (1199, true, 5099748309398012393929, 131497961, 364182879110612674216335750959700)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 1 := rfl

end CongruentPoints75

#print axioms CongruentPoints75.on_curve
#print axioms CongruentPoints75.indep
#print axioms CongruentPoints75.count
