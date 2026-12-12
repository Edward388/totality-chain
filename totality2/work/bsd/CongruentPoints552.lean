/-
  bsd/CongruentPoints552.lean — T39 goal G781: points for congruent curves in 109201–109400 with Tunnell A = 2B
  (n = 109227, 109230, 109254, 109293, 109298, 109306, 109335, 109389), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints552
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (109227, true, 20150208, 11, 68277881880),
   (109230, false, 1608255, 4, 867470175),
   (109254, true, 122598, 1, 19475568),
   (109293, false, 26806875, 521, 153599821521300),
   (109298, false, 131383, 2, 151143195),
   (109306, true, 452025, 2, 77132685),
   (109335, true, 132825625, 3, 1530773319500),
   (109389, true, 201243, 1, 75776148)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints552

#print axioms CongruentPoints552.on_curve
#print axioms CongruentPoints552.indep
#print axioms CongruentPoints552.count
