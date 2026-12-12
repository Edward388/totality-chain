/-
  bsd/CongruentPoints204.lean — T39 goal G270: points for congruent curves in 39601–39800 with Tunnell A = 2B
  (n = 39606, 39630, 39639, 39643, 39653, 39678, 39687, 39694, 39695, 39745, 39746, 39754, 39759, 39765), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints204
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (39606, true, 3684094, 5, 6811069672),
   (39630, true, 4870845, 11, 1886823225),
   (39639, true, 2391553, 6, 2967917273),
   (39643, false, 4172096303, 1152, 3387495538066535),
   (39653, false, 4275, 1, 2577540),
   (39678, false, 31192518, 41, 329267768760),
   (39687, true, 3679510422025, 9453, 1881261002106564020),
   (39694, true, 142578, 1, 51708288),
   (39695, true, 3431077020, 173, 188544275985450),
   (39745, true, 6793580766158761, 236558, 529090312812263820677709),
   (39746, true, 703298, 1, 588863232),
   (39754, true, 425062, 3, 149621824),
   (39759, true, 72679452, 41, 243439824474),
   (39765, true, 86640, 1, 22657500)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints204

#print axioms CongruentPoints204.on_curve
#print axioms CongruentPoints204.indep
#print axioms CongruentPoints204.count
