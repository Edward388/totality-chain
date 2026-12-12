/-
  bsd/CongruentPoints649.lean — T39 goal G835: points for congruent curves in 128601–128800 with Tunnell A = 2B
  (n = 128607, 128611, 128639, 128643, 128681, 128685, 128715, 128731, 128737, 128739, 128766, 128770, 128785), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints649
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (128607, true, 286407, 1, 136954620),
   (128611, false, 204687, 22, 28162179297),
   (128639, true, 591361, 1, 443866800),
   (128643, true, 790300273, 44, 21085094404745),
   (128681, true, 8292105721, 71, 752773425976440),
   (128685, true, 15999835, 11, 14719848200),
   (128715, false, 39902415, 38, 1146699626625),
   (128731, true, 154652, 1, 33704706),
   (128737, true, 448328324275225, 56758, 3605984236253577685515),
   (128739, true, 481137836881, 1614, 239305357394921935),
   (128766, true, 176418, 1, 50651568),
   (128770, true, 660150, 1, 526066200),
   (128785, false, 848856335, 82, 4988231414175)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints649

#print axioms CongruentPoints649.on_curve
#print axioms CongruentPoints649.indep
#print axioms CongruentPoints649.count
