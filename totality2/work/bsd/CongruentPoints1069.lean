/-
  bsd/CongruentPoints1069.lean — T39 goal G892: points for congruent curves in 212601–212800 with Tunnell A = 2B
  (n = 212610, 212613, 212639, 212674, 212681, 212685, 212691, 212695, 212749, 212790), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1069
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (212610, false, 8482410, 7, 17615230200),
   (212613, true, 28128699900, 251, 4148397488561130),
   (212639, true, 5801065313, 91, 420989920589412),
   (212674, true, 18463235308, 137, 2449442372989668),
   (212681, true, 885481, 1, 808845960),
   (212685, true, 277365, 1, 93762900),
   (212691, false, 85683, 1, 56982744),
   (212695, false, 527332855, 58, 11105257204125),
   (212749, true, 4665289563555625, 61504, 313876017052615192879275),
   (212790, true, 7139503840225, 1218, 19057990246672538575)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1069

#print axioms CongruentPoints1069.on_curve
#print axioms CongruentPoints1069.indep
#print axioms CongruentPoints1069.count
