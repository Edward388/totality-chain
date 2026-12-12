/-
  bsd/CongruentPoints178.lean — T39 goal G241: points for congruent curves in 34401–34600 with Tunnell A = 2B
  (n = 34405, 34431, 34451, 34469, 34486, 34491, 34510, 34523, 34527, 34539, 34546, 34590, 34591, 34593), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints178
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (34405, false, 31205, 1, 2559600),
   (34431, false, 15502943, 52, 361457574031),
   (34451, true, 212573557249, 1026, 96571702370396825),
   (34469, true, 134932687298809, 39550, 1436818964741035944123),
   (34486, false, 32316158123, 1191, 6601660378317739),
   (34491, true, 25526667, 23, 90196697016),
   (34510, true, 40460, 1, 4248300),
   (34523, false, 5801839, 40, 132312950841),
   (34527, true, 89612218609, 185, 26823354040520648),
   (34539, false, 6675423, 14, 2908002231),
   (34546, true, 299538, 1, 162843408),
   (34590, false, 861846, 5, 65736792),
   (34591, true, 2779503841, 257, 83455580009760),
   (34593, true, 865839, 5, 38980188)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints178

#print axioms CongruentPoints178.on_curve
#print axioms CongruentPoints178.indep
#print axioms CongruentPoints178.count
