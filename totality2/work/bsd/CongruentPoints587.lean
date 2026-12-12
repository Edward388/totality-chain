/-
  bsd/CongruentPoints587.lean — T39 goal G797: points for congruent curves in 116201–116400 with Tunnell A = 2B
  (n = 116205, 116209, 116246, 116258, 116261, 116270, 116290, 116303, 116335, 116337, 116358, 116382, 116385, 116394), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints587
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (116205, true, 310781641, 38, 4611538219139),
   (116209, true, 874325761, 23, 25788955812480),
   (116246, false, 34274423, 18, 91415202949),
   (116258, true, 43146203804929, 5280, 282608417281325625217),
   (116261, false, 4901, 3, 73251100),
   (116270, true, 1596070, 1, 2011048200),
   (116290, true, 359243010, 17, 6779125399200),
   (116303, true, 7321369225, 217, 415755992062860),
   (116335, true, 1050625, 3, 89195500),
   (116337, true, 616225, 2, 317109385),
   (116358, false, 51842, 1, 23718520),
   (116382, true, 8308461, 5, 22432171041),
   (116385, true, 1026882025, 79, 23260556062900),
   (116394, true, 212268, 1, 81783828)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints587

#print axioms CongruentPoints587.on_curve
#print axioms CongruentPoints587.indep
#print axioms CongruentPoints587.count
