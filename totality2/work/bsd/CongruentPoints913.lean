/-
  bsd/CongruentPoints913.lean — T39 goal G876: points for congruent curves in 181401–181600 with Tunnell A = 2B
  (n = 181415, 181454, 181474, 181493, 181510, 181526, 181555, 181570, 181587, 181589, 181599), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints913
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (181415, true, 5967585, 2, 14469818025),
   (181454, true, 42841017543025, 15318, 31108057041958676585),
   (181474, true, 2309438, 1, 3498762672),
   (181493, false, 3423251, 5, 5509962432),
   (181510, false, 3050866754, 399, 1587171512166344),
   (181526, true, 1003833, 2, 694474803),
   (181555, false, 30976, 1, 31485168),
   (181570, true, 271350, 1, 105042600),
   (181587, true, 189525, 1, 23628780),
   (181589, false, 387, 1, 3572268),
   (181599, true, 61126593, 17, 245013709248)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints913

#print axioms CongruentPoints913.on_curve
#print axioms CongruentPoints913.indep
#print axioms CongruentPoints913.count
