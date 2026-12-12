/-
  bsd/CongruentPoints970.lean — T39 goal G882: points for congruent curves in 192801–193000 with Tunnell A = 2B
  (n = 192802, 192809, 192814, 192821, 192855, 192873, 192881, 192885, 192894, 192946, 192955, 192985, 192990), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints970
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (192802, true, 3356696084874001, 111220, 136852463908804143840249),
   (192809, true, 234623, 1, 64755948),
   (192814, false, 142387786, 43, 3900115712760),
   (192821, true, 556672671025, 378, 414827269863326335),
   (192855, true, 36099489, 2, 216846491337),
   (192873, false, 6645282431, 220, 534450274946497),
   (192881, true, 244115015625, 724, 109781639170090875),
   (192885, true, 236544, 1, 66594528),
   (192894, false, 97344, 1, 51957360),
   (192946, true, 1820482, 3, 737380736),
   (192955, true, 58950509, 1, 452615072748),
   (192985, true, 116020979573175625, 624396, 30082499171762307999581125),
   (192990, false, 212415, 2, 342050625)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints970

#print axioms CongruentPoints970.on_curve
#print axioms CongruentPoints970.indep
#print axioms CongruentPoints970.count
