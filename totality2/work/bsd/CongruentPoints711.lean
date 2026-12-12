/-
  bsd/CongruentPoints711.lean — T39 goal G842: points for congruent curves in 141001–141200 with Tunnell A = 2B
  (n = 141035, 141037, 141078, 141089, 141094, 141105, 141121, 141122, 141137, 141141, 141191, 141197), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints711
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (141035, true, 343040, 1, 183151200),
   (141037, false, 2420847, 34, 253645222545),
   (141078, true, 211722, 1, 72641520),
   (141089, true, 40679815193329, 7885, 253354859933894636892),
   (141094, true, 35050878, 7, 203437677288),
   (141105, true, 3949905, 1, 7845175800),
   (141121, false, 25921, 1, 22333920),
   (141122, true, 79731742609, 610, 16941364741522023),
   (141137, true, 681750116019025, 53456, 14351860640048501122905),
   (141141, true, 141267, 1, 2242044),
   (141191, true, 437353241600, 1489, 201986770577005920),
   (141197, false, 55223, 4, 530732475)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints711

#print axioms CongruentPoints711.on_curve
#print axioms CongruentPoints711.indep
#print axioms CongruentPoints711.count
