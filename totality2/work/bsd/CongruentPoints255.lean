/-
  bsd/CongruentPoints255.lean — T39 goal G326: points for congruent curves in 49801–50000 with Tunnell A = 2B
  (n = 49802, 49829, 49858, 49873, 49894, 49910, 49913, 49915, 49929, 49966, 49970, 49974, 49993), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints255
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (49802, true, 3216803667025, 6342, 4514420288523850055),
   (49829, true, 4173804054121, 9010, 2101021802575393581),
   (49858, false, 10658, 1, 5028240),
   (49873, true, 2615811025, 118, 128985134744655),
   (49894, true, 3946813, 3, 7790056183),
   (49910, true, 364140, 1, 217662900),
   (49913, true, 91371187017, 422, 27488377693688835),
   (49915, true, 838125, 1, 765934500),
   (49929, false, 47753, 1, 3185936),
   (49966, true, 146412, 1, 52659516),
   (49970, true, 5256844, 9, 7690762772),
   (49974, true, 309174, 1, 169650720),
   (49993, true, 5253653647225, 10199, 1712567454902294040)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints255

#print axioms CongruentPoints255.on_curve
#print axioms CongruentPoints255.indep
#print axioms CongruentPoints255.count
