/-
  bsd/CongruentPoints692.lean — T39 goal G840: points for congruent curves in 137201–137400 with Tunnell A = 2B
  (n = 137206, 137217, 137237, 137265, 137270, 137306, 137310, 137345, 137361, 137389), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints692
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (137206, true, 102694878, 19, 911645492472),
   (137217, true, 671775, 1, 538990920),
   (137237, true, 140272819677, 973, 19802814829053360),
   (137265, false, 36015, 1, 25137000),
   (137270, true, 152206211430, 157, 59366470233470400),
   (137306, true, 331994, 1, 174164640),
   (137310, true, 1684336, 1, 2178688616),
   (137345, false, 4225, 1, 8923200),
   (137361, true, 1246588, 3, 178885378),
   (137389, true, 27896661229441, 1488, 147333844248684230465)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints692

#print axioms CongruentPoints692.on_curve
#print axioms CongruentPoints692.indep
#print axioms CongruentPoints692.count
