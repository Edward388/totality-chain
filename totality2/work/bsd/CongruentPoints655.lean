/-
  bsd/CongruentPoints655.lean — T39 goal G835: points for congruent curves in 129801–130000 with Tunnell A = 2B
  (n = 129846, 129859, 129882, 129883, 129890, 129914, 129935, 129943, 129955, 129962, 129983), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints655
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (129846, false, 1104098, 3, 402355304),
   (129859, false, 1569375, 4, 1705799025),
   (129882, true, 183750, 1, 55717200),
   (129883, true, 39719390347, 347, 7276530541813260),
   (129890, true, 46909510, 19, 9196193400),
   (129914, true, 4105349329, 106, 245852776727175),
   (129935, true, 637065, 2, 294047325),
   (129943, true, 117359000929, 855, 23609830558340908),
   (129955, true, 2973244, 3, 4713465322),
   (129962, true, 2129792888125, 2109, 2991506632708402025),
   (129983, false, 6975, 1, 10840080)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints655

#print axioms CongruentPoints655.on_curve
#print axioms CongruentPoints655.indep
#print axioms CongruentPoints655.count
