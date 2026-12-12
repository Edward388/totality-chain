/-
  bsd/CongruentPoints1158.lean — T39 goal G901: points for congruent curves in 230401–230600 with Tunnell A = 2B
  (n = 230415, 230430, 230453, 230537), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1158
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (230415, false, 43197135, 17, 333076638600),
   (230430, true, 124017771645, 731, 5208182221397625),
   (230453, true, 51527277084402025, 369886, 9251163469546203800576595),
   (230537, true, 568344375, 49, 3074494644600)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 4 := rfl

end CongruentPoints1158

#print axioms CongruentPoints1158.on_curve
#print axioms CongruentPoints1158.indep
#print axioms CongruentPoints1158.count
