/-
  bsd/CongruentPoints500.lean — T39 goal G756: points for congruent curves in 98801–99000 with Tunnell A = 2B
  (n = 98805, 98810, 98814, 98826, 98895, 98938, 98957, 98987, 98990), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints500
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (98805, true, 6172032808895640625, 2548288, 15250458798749121937129964375),
   (98810, true, 19850929, 4, 88163647383),
   (98814, true, 628674018, 71, 9616745503008),
   (98826, false, 28224, 1, 15911280),
   (98895, true, 577980, 1, 432929250),
   (98938, false, 60876207, 44, 1417000648665),
   (98957, true, 411529301854225, 58474, 4752014854119903589935),
   (98987, false, 16354975, 44, 772184544495),
   (98990, false, 1232010, 11, 13224346200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints500

#print axioms CongruentPoints500.on_curve
#print axioms CongruentPoints500.indep
#print axioms CongruentPoints500.count
