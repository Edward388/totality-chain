/-
  bsd/CongruentPoints834.lean — T39 goal G859: points for congruent curves in 165601–165800 with Tunnell A = 2B
  (n = 165614, 165615, 165711, 165715, 165742, 165790), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints834
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (165614, false, 779131063, 1426, 9400267127453349),
   (165615, true, 491415, 1, 324333900),
   (165711, true, 100586577, 11, 988564878756),
   (165715, true, 1973515, 3, 1815633800),
   (165742, false, 34458062, 31, 912836120400),
   (165790, true, 5882890, 3, 13802165000)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints834

#print axioms CongruentPoints834.on_curve
#print axioms CongruentPoints834.indep
#print axioms CongruentPoints834.count
