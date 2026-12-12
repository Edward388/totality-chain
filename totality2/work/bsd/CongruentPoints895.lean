/-
  bsd/CongruentPoints895.lean — T39 goal G874: points for congruent curves in 177801–178000 with Tunnell A = 2B
  (n = 177846, 177866, 177879, 177905, 177926, 177974), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints895
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (177846, true, 18472331223025, 474, 79392877875868851415),
   (177866, true, 66809834, 1, 546083494320),
   (177879, false, 39204, 1, 34353990),
   (177905, true, 3237871, 3, 5064030244),
   (177926, false, 1059247, 4, 2719566297),
   (177974, true, 3478750, 3, 5759646200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints895

#print axioms CongruentPoints895.on_curve
#print axioms CongruentPoints895.indep
#print axioms CongruentPoints895.count
