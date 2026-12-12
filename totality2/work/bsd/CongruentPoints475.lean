/-
  bsd/CongruentPoints475.lean — T39 goal G719: points for congruent curves in 93801–94000 with Tunnell A = 2B
  (n = 93806, 93815, 93829, 93854, 93867, 93882, 93885, 93907, 93918, 93930, 93961, 93985, 93990, 93995), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints475
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (93806, true, 95922, 1, 6205584),
   (93815, true, 303770041, 14, 5284699533861),
   (93829, true, 404960413225, 2024, 81112886770138155),
   (93854, true, 138625905625, 298, 51520519434678525),
   (93867, true, 43835889, 20, 149787232713),
   (93882, true, 2343750, 1, 3585240000),
   (93885, true, 4601685, 7, 236421900),
   (93907, true, 1049914641364230625, 2313364, 944548477929367490864048175),
   (93918, true, 176418, 1, 62726400),
   (93930, false, 1245456, 5, 2221685928),
   (93961, true, 1050340069321, 3281, 290072455140950040),
   (93985, true, 165523834522902025, 7839, 67342743871698638931336100),
   (93990, false, 4637610, 37, 276917209200),
   (93995, true, 945169248396025, 56278, 27578886697102429398075)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints475

#print axioms CongruentPoints475.on_curve
#print axioms CongruentPoints475.indep
#print axioms CongruentPoints475.count
