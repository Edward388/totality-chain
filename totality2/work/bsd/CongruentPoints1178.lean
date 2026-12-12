/-
  bsd/CongruentPoints1178.lean — T39 goal G903: points for congruent curves in 234401–234600 with Tunnell A = 2B
  (n = 234471, 234479, 234481, 234526, 234530, 234546, 234559), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1178
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (234471, true, 32552285222521, 2626, 185496546335938002235),
   (234479, true, 6527241, 2, 16503040995),
   (234481, false, 176400, 1, 64882020),
   (234526, false, 915756682, 361, 924486172011912),
   (234530, true, 894645, 1, 816612075),
   (234546, false, 999998, 3, 1859019904),
   (234559, true, 1675059766081, 2346, 1381436814183146695)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints1178

#print axioms CongruentPoints1178.on_curve
#print axioms CongruentPoints1178.indep
#print axioms CongruentPoints1178.count
