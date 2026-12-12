/-
  bsd/CongruentPoints615.lean — T39 goal G815: points for congruent curves in 121801–122000 with Tunnell A = 2B
  (n = 121830, 121857, 121858, 121907, 121965, 121974), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints615
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (121830, true, 1678650, 1, 2169169200),
   (121857, true, 86853173445025, 16853, 742385199196056953420),
   (121858, false, 1498662, 31, 143348685480),
   (121907, true, 305525, 1, 154851180),
   (121965, true, 132540, 1, 18886950),
   (121974, true, 526768643976481, 30030, 11823579714335690479121)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints615

#print axioms CongruentPoints615.on_curve
#print axioms CongruentPoints615.indep
#print axioms CongruentPoints615.count
