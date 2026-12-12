/-
  bsd/CongruentPoints683.lean — T39 goal G839: points for congruent curves in 135401–135600 with Tunnell A = 2B
  (n = 135415, 135439, 135442, 135494, 135505), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints683
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (135415, true, 2641746369025, 2834, 3912987287122856025),
   (135439, true, 55199149329769, 19995, 79633649933462661272),
   (135442, true, 4520572201, 90, 294855202752949),
   (135494, true, 124044757, 3, 1381486458709),
   (135505, false, 51984, 1, 28531236)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 5 := rfl

end CongruentPoints683

#print axioms CongruentPoints683.on_curve
#print axioms CongruentPoints683.indep
#print axioms CongruentPoints683.count
