/-
  bsd/CongruentPoints779.lean — T39 goal G851: points for congruent curves in 154601–154800 with Tunnell A = 2B
  (n = 154614, 154622, 154682, 154695, 154734, 154767, 154771, 154774, 154786, 154798), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints779
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (154614, false, 2820866, 5, 4438460152),
   (154622, true, 1694173, 3, 1257700535),
   (154682, true, 1916882, 1, 2645297160),
   (154695, false, 99225, 1, 37384200),
   (154734, false, 341961222, 61, 8565860794392),
   (154767, false, 75433583, 24, 412594832825),
   (154771, true, 2343566150414449, 40238, 112802524975733691845535),
   (154774, false, 28048275, 17, 184531032495),
   (154786, true, 43186870365205332481, 16285052, 88175083379427600983308239105),
   (154798, true, 255150, 1, 102453120)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints779

#print axioms CongruentPoints779.on_curve
#print axioms CongruentPoints779.indep
#print axioms CongruentPoints779.count
