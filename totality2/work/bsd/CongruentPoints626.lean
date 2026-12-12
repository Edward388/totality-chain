/-
  bsd/CongruentPoints626.lean — T39 goal G821: points for congruent curves in 124001–124200 with Tunnell A = 2B
  (n = 124001, 124009, 124062, 124066, 124073, 124085, 124089, 124090, 124135, 124165, 124186, 124194), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints626
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (124001, true, 380108007841, 929, 224867707162395360),
   (124009, true, 2695374889, 123, 100472124010060),
   (124062, false, 470327, 2, 108553445),
   (124066, true, 308898, 1, 157225152),
   (124073, true, 1443955524625470025, 325072, 1735053303719448185522392005),
   (124085, true, 51495275, 1, 369530093400),
   (124089, true, 385257159, 13, 7550604176220),
   (124090, true, 727098120069049, 32406, 19288571410568234647693),
   (124135, true, 994586216517721, 89489, 972585904492967242056),
   (124165, false, 17426812615, 382, 654642484544475),
   (124186, true, 62124062, 1, 489653540376),
   (124194, true, 360150, 1, 202877640)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints626

#print axioms CongruentPoints626.on_curve
#print axioms CongruentPoints626.indep
#print axioms CongruentPoints626.count
