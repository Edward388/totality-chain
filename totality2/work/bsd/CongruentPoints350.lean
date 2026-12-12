/-
  bsd/CongruentPoints350.lean — T39 goal G477: points for congruent curves in 68801–69000 with Tunnell A = 2B
  (n = 68817, 68839, 68897, 68926, 68969, 68973), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints350
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (68817, true, 2157961, 5, 1913613416),
   (68839, true, 31377152, 19, 107303976624),
   (68897, true, 148508954280625, 28777, 1670903832610400902800),
   (68926, true, 141858288, 31, 1494097351032),
   (68969, true, 5724283221774049, 235077, 323138654707068532469800),
   (68973, true, 1918225, 2, 2629119185)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints350

#print axioms CongruentPoints350.on_curve
#print axioms CongruentPoints350.indep
#print axioms CongruentPoints350.count
