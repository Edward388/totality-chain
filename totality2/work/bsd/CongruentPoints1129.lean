/-
  bsd/CongruentPoints1129.lean — T39 goal G898: points for congruent curves in 224601–224800 with Tunnell A = 2B
  (n = 224617, 224706, 224755, 224786, 224790), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1129
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (224617, true, 81505345199502028561, 12628195, 660963560437097034916917843816),
   (224706, false, 28322, 1, 37514512),
   (224755, true, 1618805, 1, 2039694300),
   (224786, true, 1367858, 1, 1578035088),
   (224790, true, 466725, 1, 279434925)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 5 := rfl

end CongruentPoints1129

#print axioms CongruentPoints1129.on_curve
#print axioms CongruentPoints1129.indep
#print axioms CongruentPoints1129.count
