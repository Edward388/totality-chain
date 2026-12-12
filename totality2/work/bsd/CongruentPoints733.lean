/-
  bsd/CongruentPoints733.lean — T39 goal G844: points for congruent curves in 145401–145600 with Tunnell A = 2B
  (n = 145403, 145405, 145410, 145435, 145439, 145446, 145515, 145535, 145574), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints733
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (145403, true, 322362913, 36, 4695954981425),
   (145405, true, 135652893277048225, 398286, 49234875810154155785494025),
   (145410, true, 171610, 1, 37754200),
   (145435, true, 721458665, 4, 19378266388875),
   (145439, true, 187489, 1, 51232560),
   (145446, false, 30246, 1, 24742080),
   (145515, true, 329725, 1, 169898300),
   (145535, true, 201956590940, 1061, 53069828087977350),
   (145574, true, 6736106, 5, 14711655504)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints733

#print axioms CongruentPoints733.on_curve
#print axioms CongruentPoints733.indep
#print axioms CongruentPoints733.count
