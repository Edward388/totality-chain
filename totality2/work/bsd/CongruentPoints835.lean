/-
  bsd/CongruentPoints835.lean — T39 goal G859: points for congruent curves in 165801–166000 with Tunnell A = 2B
  (n = 165810, 165815, 165819, 165830, 165935, 165966, 165990, 165991), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints835
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (165810, false, 18903750, 11, 29222109000),
   (165815, true, 241865, 1, 86595600),
   (165819, true, 3103756797, 119, 113074010993196),
   (165830, true, 742630, 1, 623809200),
   (165935, true, 71517985, 19, 330413090700),
   (165966, true, 50786287525, 513, 5840026257680515),
   (165990, true, 7702134, 5, 18007738848),
   (165991, false, 744464, 11, 17317820100)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints835

#print axioms CongruentPoints835.on_curve
#print axioms CongruentPoints835.indep
#print axioms CongruentPoints835.count
