/-
  bsd/CongruentPoints251.lean — T39 goal G322: points for congruent curves in 49001–49200 with Tunnell A = 2B
  (n = 49007, 49021, 49031, 49039, 49042, 49055, 49062, 49081, 49110, 49119, 49134, 49135, 49153, 49166, 49178, 49191), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints251
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (49007, false, 670761, 5, 839678112),
   (49021, true, 54148645621, 393, 12476535242165540),
   (49031, true, 6895608150601, 1927, 18101202443756946360),
   (49039, true, 1338649, 3, 1462216600),
   (49042, true, 337842, 1, 194287920),
   (49055, true, 21946941025, 362, 3108731540273175),
   (49062, false, 514637396, 135, 16587849879692),
   (49081, false, 34969, 1, 6440280),
   (49110, false, 318096, 293, 2377849029192),
   (49119, false, 567, 1, 1169532),
   (49134, true, 196532466, 49, 2203612416720),
   (49135, true, 56570550415, 911, 9325758043530000),
   (49153, true, 1723969, 5, 1587621828),
   (49166, true, 19699580973241, 2382, 87426266699942240525),
   (49178, true, 8020972, 7, 21667056300),
   (49191, true, 54777, 1, 5640264)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints251

#print axioms CongruentPoints251.on_curve
#print axioms CongruentPoints251.indep
#print axioms CongruentPoints251.count
