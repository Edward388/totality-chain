/-
  bsd/CongruentPoints943.lean — T39 goal G879: points for congruent curves in 187401–187600 with Tunnell A = 2B
  (n = 187431, 187519, 187530, 187546, 187581), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints943
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (187431, true, 700576313725088161, 1642415, 405904507214986288231347716),
   (187519, true, 50925312, 11, 325348026096),
   (187530, true, 189525, 1, 11940075),
   (187546, true, 51154238, 7, 359914026408),
   (187581, false, 11163, 1, 19783764)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 5 := rfl

end CongruentPoints943

#print axioms CongruentPoints943.on_curve
#print axioms CongruentPoints943.indep
#print axioms CongruentPoints943.count
