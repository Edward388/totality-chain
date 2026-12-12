/-
  bsd/CongruentPoints457.lean — T39 goal G694: points for congruent curves in 90201–90400 with Tunnell A = 2B
  (n = 90206, 90214, 90230, 90255, 90259, 90285, 90321, 90335, 90345, 90365, 90370, 90389, 90390, 90391), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints457
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (90206, true, 181443836471881, 5060, 2443870243614172321221),
   (90214, true, 90988, 1, 3572268),
   (90230, true, 1524721079096329, 117694, 34099982202609966951867),
   (90255, true, 65825980, 13, 519531547150),
   (90259, false, 274576, 5, 1173606468),
   (90285, true, 6555900, 7, 12388012650),
   (90321, false, 735488, 7, 3742753456),
   (90335, true, 198025, 1, 78417900),
   (90345, true, 1655280, 1, 2126470500),
   (90365, false, 376475, 3, 442327600),
   (90370, false, 19394606, 27, 277272405872),
   (90389, false, 1091096253, 1321, 5210055603998076),
   (90390, true, 507840, 1, 356122800),
   (90391, true, 20394469375, 223, 2840894282723700)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints457

#print axioms CongruentPoints457.on_curve
#print axioms CongruentPoints457.indep
#print axioms CongruentPoints457.count
