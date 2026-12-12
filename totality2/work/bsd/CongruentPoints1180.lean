/-
  bsd/CongruentPoints1180.lean — T39 goal G903: points for congruent curves in 234801–235000 with Tunnell A = 2B
  (n = 234821, 234843, 234865, 234870, 234877, 234895, 234915, 234983), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1180
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (234821, false, 39083, 3, 417733316),
   (234843, false, 12024375, 14, 154069366275),
   (234865, true, 575539975, 39, 10825851637700),
   (234870, false, 63504, 1, 56982744),
   (234877, true, 158072221, 5, 1986019384644),
   (234895, true, 20482844, 1, 92695110522),
   (234915, false, 22500, 1, 35075250),
   (234983, true, 41975069719489, 7100, 260895354014039435487)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1180

#print axioms CongruentPoints1180.on_curve
#print axioms CongruentPoints1180.indep
#print axioms CongruentPoints1180.count
