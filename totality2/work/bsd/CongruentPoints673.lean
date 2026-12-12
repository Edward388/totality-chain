/-
  bsd/CongruentPoints673.lean — T39 goal G837: points for congruent curves in 133401–133600 with Tunnell A = 2B
  (n = 133406, 133438, 133442, 133455, 133458, 133486, 133505, 133529, 133530, 133566, 133586, 133590), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints673
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (133406, false, 853776, 5, 2978992632),
   (133438, true, 1084024346475625, 7828, 35689971338648476915275),
   (133442, true, 59275171652975041, 602070, 8341211825663996356524161),
   (133455, false, 1695204, 13, 29282106294),
   (133458, true, 38057773, 9, 225111727295),
   (133486, true, 22374233879881, 12136, 50522864778447143355),
   (133505, true, 85669243953996741025, 2939272, 792862791885386924031613731825),
   (133529, true, 290393536, 45, 1804593175784),
   (133530, false, 25230, 1, 20827800),
   (133566, true, 18100114, 5, 75683803888),
   (133586, false, 578, 3, 28904624),
   (133590, true, 266085, 1, 118703475)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints673

#print axioms CongruentPoints673.on_curve
#print axioms CongruentPoints673.indep
#print axioms CongruentPoints673.count
