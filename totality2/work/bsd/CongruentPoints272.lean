/-
  bsd/CongruentPoints272.lean — T39 goal G344: points for congruent curves in 53201–53400 with Tunnell A = 2B
  (n = 53215, 53237, 53246, 53265, 53286, 53295, 53326, 53351, 53357, 53395, 53399), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints272
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (53215, true, 30326481025, 143, 5277804002792400),
   (53237, false, 14266367, 228, 10452837373055),
   (53246, true, 4406462, 7, 7454150544),
   (53265, true, 3845521, 5, 7074511444),
   (53286, false, 28322, 1, 7596008),
   (53295, true, 63580, 1, 8742250),
   (53326, true, 14770808844961, 7990, 55240033104501295791),
   (53351, true, 91817071, 27, 796972176280),
   (53357, true, 12432181, 15, 11387877796),
   (53395, true, 8036226025, 278, 618175390806675),
   (53399, true, 3567431236512529, 258298, 11008539682661164954095)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints272

#print axioms CongruentPoints272.on_curve
#print axioms CongruentPoints272.indep
#print axioms CongruentPoints272.count
