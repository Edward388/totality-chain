/-
  bsd/CongruentPoints1137.lean — T39 goal G899: points for congruent curves in 226201–226400 with Tunnell A = 2B
  (n = 226226, 226259, 226290, 226299, 226329, 226335, 226349, 226383, 226387, 226389, 226393), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1137
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (226226, true, 2785337, 2, 4396379469),
   (226259, true, 11110275, 7, 2411670360),
   (226290, true, 229900, 1, 19457900),
   (226299, false, 186624, 1, 55293840),
   (226329, true, 370049572489, 378, 224246215627251805),
   (226335, true, 374460, 1, 182549250),
   (226349, true, 142075900, 21, 1205087344390),
   (226383, true, 289543857, 14, 4868679955455),
   (226387, true, 41955257516074928041, 6946950, 262380363119648233312232407411),
   (226389, true, 240189, 1, 39325860),
   (226393, true, 297025, 1, 104790420)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints1137

#print axioms CongruentPoints1137.on_curve
#print axioms CongruentPoints1137.indep
#print axioms CongruentPoints1137.count
