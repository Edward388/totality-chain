/-
  bsd/CongruentPoints560.lean — T39 goal G782: points for congruent curves in 110801–111000 with Tunnell A = 2B
  (n = 110805, 110810, 110814, 110815, 110851, 110883, 110890, 110905, 110949, 110953), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints560
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (110805, true, 310005, 1, 161202600),
   (110810, false, 5140890, 7, 3961568400),
   (110814, true, 881061, 1, 820439325),
   (110815, true, 1600065, 2, 1944767175),
   (110851, true, 8209147555921, 5298, 21765598947802235825),
   (110883, true, 498525, 1, 343172880),
   (110890, false, 43264, 1, 21237216),
   (110905, false, 107584, 1, 8835336),
   (110949, true, 736653, 1, 625045932),
   (110953, true, 170454205321, 390, 70028136760611619)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints560

#print axioms CongruentPoints560.on_curve
#print axioms CongruentPoints560.indep
#print axioms CongruentPoints560.count
