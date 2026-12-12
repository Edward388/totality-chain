/-
  bsd/CongruentPoints266.lean — T39 goal G338: points for congruent curves in 52001–52200 with Tunnell A = 2B
  (n = 52001, 52015, 52018, 52026, 52046, 52049, 52059, 52070, 52085, 52098, 52122, 52133, 52170, 52193, 52199), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints266
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (52001, true, 11424839404225, 8228, 36737632208215999905),
   (52015, false, 1283689, 5, 235265184),
   (52018, false, 2455262, 21, 35738744320),
   (52026, false, 55223, 2, 47150299),
   (52046, false, 509012, 9, 2985708572),
   (52049, true, 2563201, 7, 409599840),
   (52059, true, 231361, 2, 48496825),
   (52070, true, 42740081, 4, 279364030071),
   (52085, false, 6875, 9, 349811000),
   (52098, true, 6295650, 7, 14439595680),
   (52122, true, 95922, 1, 24939720),
   (52133, true, 73455397, 21, 597926931580),
   (52170, true, 193029, 1, 81651267),
   (52193, false, 1895225, 27, 52315544080),
   (52199, false, 86247, 191, 559243462512)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints266

#print axioms CongruentPoints266.on_curve
#print axioms CongruentPoints266.indep
#print axioms CongruentPoints266.count
