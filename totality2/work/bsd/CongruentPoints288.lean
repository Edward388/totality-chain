/-
  bsd/CongruentPoints288.lean — T39 goal G361: points for congruent curves in 56401–56600 with Tunnell A = 2B
  (n = 56405, 56406, 56414, 56447, 56451, 56459, 56469, 56474, 56485, 56491, 56535, 56551, 56559, 56581), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints288
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (56405, true, 340605, 1, 196037100),
   (56406, true, 629442, 1, 497373624),
   (56414, false, 13148683, 17, 34954096779),
   (56447, true, 3224536225, 239, 2173299142560),
   (56451, false, 3, 1, 97776),
   (56459, true, 255025, 2, 59828865),
   (56469, true, 60959471349, 689, 13517485256434320),
   (56474, true, 69938, 1, 10910328),
   (56485, false, 313551, 8, 2016635607),
   (56491, true, 3907375081, 172, 220777780860555),
   (56535, false, 27735, 1, 8204400),
   (56551, true, 272473, 2, 79289643),
   (56559, true, 64754399100, 611, 15577367206663170),
   (56581, true, 54261179, 29, 192084573660)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints288

#print axioms CongruentPoints288.on_curve
#print axioms CongruentPoints288.indep
#print axioms CongruentPoints288.count
