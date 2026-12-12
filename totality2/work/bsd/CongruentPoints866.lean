/-
  bsd/CongruentPoints866.lean — T39 goal G872: points for congruent curves in 172001–172200 with Tunnell A = 2B
  (n = 172003, 172081, 172086, 172095, 172106, 172135, 172146), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints866
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (172003, true, 341388961225, 1204, 136248490159637115),
   (172081, true, 136460233, 24, 1095639210757),
   (172086, true, 211968, 1, 56979648),
   (172095, false, 866704839, 757, 2903212666370016),
   (172106, true, 176418, 1, 16282728),
   (172135, true, 165993911740, 809, 49668766730653650),
   (172146, true, 52831662, 1, 384006967344)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints866

#print axioms CongruentPoints866.on_curve
#print axioms CongruentPoints866.indep
#print axioms CongruentPoints866.count
