/-
  bsd/CongruentPoints911.lean — T39 goal G876: points for congruent curves in 181001–181200 with Tunnell A = 2B
  (n = 181030, 181034, 181038, 181041, 181074, 181095, 181109, 181118, 181155, 181185), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints911
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (181030, false, 118336, 1, 47127312),
   (181034, true, 502768, 1, 332581032),
   (181038, true, 17258956, 5, 69191154604),
   (181041, true, 207088, 1, 45755612),
   (181074, false, 2447486, 5, 5957674912),
   (181095, true, 423534216628354225, 1483097, 93661542931696376023899100),
   (181109, false, 4941, 1, 12725820),
   (181118, true, 206082, 1, 44631840),
   (181155, true, 249600, 1, 85784400),
   (181185, true, 363799368465, 1229, 144575712415052100)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints911

#print axioms CongruentPoints911.on_curve
#print axioms CongruentPoints911.indep
#print axioms CongruentPoints911.count
