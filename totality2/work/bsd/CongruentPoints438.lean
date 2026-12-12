/-
  bsd/CongruentPoints438.lean — T39 goal G662: points for congruent curves in 86401–86600 with Tunnell A = 2B
  (n = 86410, 86435, 86469, 86478, 86479, 86487, 86489, 86541, 86554, 86559, 86574, 86578), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints438
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (86410, false, 79210, 1, 9718800),
   (86435, true, 43204448315, 589, 6465172311019800),
   (86469, false, 4100, 1, 5530490),
   (86478, true, 211722, 1, 88923240),
   (86479, true, 16226993, 1, 65365848912),
   (86487, true, 6544183, 3, 16622224820),
   (86489, true, 603046249, 54, 13451744686445),
   (86541, true, 62705136, 23, 339313167180),
   (86554, false, 67600, 1, 14054040),
   (86559, true, 25597308, 7, 127716262542),
   (86574, false, 3008423, 6, 1412282179),
   (86578, true, 95922, 1, 12789600)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints438

#print axioms CongruentPoints438.on_curve
#print axioms CongruentPoints438.indep
#print axioms CongruentPoints438.count
