/-
  bsd/CongruentPoints419.lean — T39 goal G635: points for congruent curves in 82601–82800 with Tunnell A = 2B
  (n = 82615, 82621, 82639, 82645, 82677, 82678, 82685, 82695, 82739, 82767, 82771, 82786, 82794), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints419
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (82615, true, 3660855025, 159, 181914418917100),
   (82621, false, 204687, 4, 590861943),
   (82639, true, 3434077201, 79, 198957844359120),
   (82645, false, 262205, 9, 3425221700),
   (82677, false, 6627, 1, 6708780),
   (82678, true, 141772, 1, 43363740),
   (82685, false, 19425915, 17, 61333899900),
   (82695, true, 22434856320593809, 194005, 3327857764467764397132248),
   (82739, true, 91400533, 17, 843389493828),
   (82767, true, 82908, 1, 1391670),
   (82771, true, 2667619201, 162, 79973541696295),
   (82786, true, 1996236, 1, 2818019820),
   (82794, true, 231852, 1, 104278356)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints419

#print axioms CongruentPoints419.on_curve
#print axioms CongruentPoints419.indep
#print axioms CongruentPoints419.count
