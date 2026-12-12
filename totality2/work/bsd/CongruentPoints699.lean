/-
  bsd/CongruentPoints699.lean — T39 goal G841: points for congruent curves in 138601–138800 with Tunnell A = 2B
  (n = 138606, 138615, 138653, 138669, 138774, 138782, 138785), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints699
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (138606, true, 3157729, 4, 3994527185),
   (138615, false, 14400, 1, 16543800),
   (138653, true, 257725, 1, 110290440),
   (138669, false, 8619, 1, 12848940),
   (138774, true, 10593082, 3, 34236841024),
   (138782, false, 17405150, 23, 297554448240),
   (138785, false, 968256, 5, 3278474472)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints699

#print axioms CongruentPoints699.on_curve
#print axioms CongruentPoints699.indep
#print axioms CongruentPoints699.count
