/-
  bsd/CongruentPoints759.lean — T39 goal G847: points for congruent curves in 150601–150800 with Tunnell A = 2B
  (n = 150654, 150665, 150679, 150717, 150735, 150745), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints759
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (150654, true, 151725, 1, 7009695),
   (150665, true, 31076220906025, 11644, 130551223343861858475),
   (150679, true, 354571192924, 1309, 144711100518294570),
   (150717, true, 277725, 1, 122933160),
   (150735, true, 597529, 1, 446951692),
   (150745, true, 71561817145, 158, 19117043046826725)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints759

#print axioms CongruentPoints759.on_curve
#print axioms CongruentPoints759.indep
#print axioms CongruentPoints759.count
