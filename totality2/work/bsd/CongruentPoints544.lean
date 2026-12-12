/-
  bsd/CongruentPoints544.lean — T39 goal G780: points for congruent curves in 107601–107800 with Tunnell A = 2B
  (n = 107635, 107646, 107655, 107666, 107670, 107679, 107681, 107695, 107707, 107715, 107726, 107729, 107746), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints544
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (107635, true, 116699, 1, 15404268),
   (107646, true, 159903744, 31, 1541885304960),
   (107655, true, 8184112535227225, 238731, 489980651645187418879900),
   (107666, true, 974242, 3, 99676576),
   (107670, false, 27573026, 21, 202984572232),
   (107679, true, 324329148, 41, 4846612623138),
   (107681, true, 42637707121, 521, 6409936715237040),
   (107695, true, 3898559, 5, 5567142252),
   (107707, true, 28124559547, 227, 4623846006654420),
   (107715, false, 12396900, 19, 129767350050),
   (107726, false, 62719956, 41, 1345372127580),
   (107729, true, 440657, 1, 283640784),
   (107746, true, 457338095388237361, 1755428, 212696000895902818415513175)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints544

#print axioms CongruentPoints544.on_curve
#print axioms CongruentPoints544.indep
#print axioms CongruentPoints544.count
