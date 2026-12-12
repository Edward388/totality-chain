/-
  bsd/CongruentPoints1082.lean — T39 goal G893: points for congruent curves in 215201–215400 with Tunnell A = 2B
  (n = 215202, 215209, 215213, 215215, 215229, 215254, 215265, 215319, 215326, 215339, 215345, 215346, 215349, 215354, 215366, 215389, 215390), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1082
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (215202, true, 12768652, 7, 25728833780),
   (215209, true, 122053108321, 741, 10673996238593000),
   (215213, false, 3586387275, 751, 7265864828107740),
   (215215, true, 14542385, 4, 53879536425),
   (215229, true, 9113913001, 134, 787979398231565),
   (215254, false, 7234708, 7, 20644113204),
   (215265, true, 7625535, 1, 21049043400),
   (215319, false, 20631, 1, 30785040),
   (215326, false, 62974, 1, 51672720),
   (215339, true, 224130737, 16, 3252382235241),
   (215345, false, 207025, 1, 26972400),
   (215346, true, 12964798257, 118, 1436188080729591),
   (215349, true, 367701, 1, 180727560),
   (215354, false, 188442, 1, 45252528),
   (215366, true, 351122, 1, 164325096),
   (215389, true, 4661928026125969, 57450, 314586024069240723185297),
   (215390, false, 65693831, 18, 190851719597)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints1082

#print axioms CongruentPoints1082.on_curve
#print axioms CongruentPoints1082.indep
#print axioms CongruentPoints1082.count
