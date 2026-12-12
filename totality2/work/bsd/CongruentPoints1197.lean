/-
  bsd/CongruentPoints1197.lean — T39 goal G905: points for congruent curves in 238201–238400 with Tunnell A = 2B
  (n = 238205, 238210, 238245, 238255, 238355, 238357, 238381, 238386, 238389), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1197
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (238205, true, 475592718645, 1271, 192742892258865300),
   (238210, false, 11642410, 7, 2847912600),
   (238245, true, 8654394841, 170, 487772458461611),
   (238255, true, 117903221805625, 20033, 749036007226471660500),
   (238355, true, 87917180, 7, 817041679350),
   (238357, false, 8763908, 9, 50928253370),
   (238381, true, 329472, 1, 130546416),
   (238386, false, 1176863442, 137, 148086932064192),
   (238389, true, 752767858581, 389, 652367578882193820)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints1197

#print axioms CongruentPoints1197.on_curve
#print axioms CongruentPoints1197.indep
#print axioms CongruentPoints1197.count
