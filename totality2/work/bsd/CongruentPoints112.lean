/-
  bsd/CongruentPoints112.lean — T39 goal G171: points for congruent curves in 21201–21400 with Tunnell A = 2B
  (n = 21255, 21257, 21274, 21279, 21314, 21318, 21335, 21358, 21367, 21369, 21385, 21389, 21390), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints112
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (21255, true, 3553225, 7, 6403646600),
   (21257, true, 537289, 5, 58027212),
   (21274, true, 40678, 1, 6992832),
   (21279, true, 725946600625, 3699, 566599149696623300),
   (21314, false, 20736, 1, 709920),
   (21318, false, 12482, 1, 1930760),
   (21335, true, 816202902640225, 69486, 23131857169368359592425),
   (21358, false, 152743979, 85, 271146573819),
   (21367, true, 3753968, 11, 5273442300),
   (21369, true, 1540081, 5, 1792569896),
   (21385, true, 54665, 1, 11762400),
   (21389, true, 345870316612921, 106406, 4592487207967944531675),
   (21390, true, 44206, 1, 8133904)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints112

#print axioms CongruentPoints112.on_curve
#print axioms CongruentPoints112.indep
#print axioms CongruentPoints112.count
