/-
  bsd/CongruentPoints348.lean — T39 goal G471: points for congruent curves in 68401–68600 with Tunnell A = 2B
  (n = 68401, 68402, 68419, 68430, 68441, 68470, 68474, 68482, 68489, 68529, 68541, 68561, 68569, 68586), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints348
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (68401, false, 686857, 11, 6835657512),
   (68402, true, 4292352, 7, 5555515680),
   (68419, true, 75808252, 33, 121710148586),
   (68430, false, 4412412020, 839, 3186241807086100),
   (68441, false, 29241, 1, 10581480),
   (68470, false, 7220, 1, 5785500),
   (68474, true, 77452, 1, 10073316),
   (68482, true, 249218, 1, 119624640),
   (68489, true, 4477450340545009, 147459, 282545166525146741976200),
   (68529, true, 108624015849, 34, 35800464914784045),
   (68541, true, 2226544, 3, 3192307460),
   (68561, false, 67600, 1, 2974140),
   (68569, true, 11001600, 11, 23963639280),
   (68586, true, 112000938, 17, 1166601770208)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints348

#print axioms CongruentPoints348.on_curve
#print axioms CongruentPoints348.indep
#print axioms CongruentPoints348.count
