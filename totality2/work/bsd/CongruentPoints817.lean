/-
  bsd/CongruentPoints817.lean — T39 goal G858: points for congruent curves in 162201–162400 with Tunnell A = 2B
  (n = 162255, 162281, 162285, 162305, 162309, 162318, 162370, 162395), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints817
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (162255, false, 11025, 1, 16997400),
   (162281, true, 259081, 1, 102797640),
   (162285, true, 230640, 1, 78705900),
   (162305, false, 15895, 1, 20364300),
   (162309, true, 357532, 1, 190483874),
   (162318, false, 7845209763, 629, 5645536432275735),
   (162370, true, 1379170, 1, 1608406800),
   (162395, true, 7355635225, 202, 273866443401525)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints817

#print axioms CongruentPoints817.on_curve
#print axioms CongruentPoints817.indep
#print axioms CongruentPoints817.count
