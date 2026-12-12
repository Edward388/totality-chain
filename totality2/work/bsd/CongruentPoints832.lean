/-
  bsd/CongruentPoints832.lean — T39 goal G859: points for congruent curves in 165201–165400 with Tunnell A = 2B
  (n = 165230, 165233, 165306, 165315, 165346, 165362, 165394), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints832
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (165230, true, 3303980, 1, 5998081500),
   (165233, false, 119025, 1, 39539760),
   (165306, true, 169362, 1, 15162264),
   (165315, true, 412064169, 38, 6818051200653),
   (165346, true, 192512, 1, 43261056),
   (165362, false, 3168400, 73, 1568550955560),
   (165394, false, 656, 1, 4236120)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints832

#print axioms CongruentPoints832.on_curve
#print axioms CongruentPoints832.indep
#print axioms CongruentPoints832.count
