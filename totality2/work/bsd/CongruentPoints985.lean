/-
  bsd/CongruentPoints985.lean — T39 goal G883: points for congruent curves in 195801–196000 with Tunnell A = 2B
  (n = 195806, 195814, 195817, 195843, 195846, 195865, 195874, 195891, 195910, 195915, 195954), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints985
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (195806, true, 86742058, 21, 76679979272),
   (195814, true, 193860755350, 867, 55548448567277120),
   (195817, true, 9066590776283404081, 5881555, 18146137569730082510818084104),
   (195843, false, 8045568, 7, 14836111200),
   (195846, false, 56454, 1, 44557920),
   (195865, true, 2449225, 3, 2661094700),
   (195874, false, 98192, 1, 53108952),
   (195891, false, 112659, 1, 53788680),
   (195910, true, 140075650, 21, 1304944755400),
   (195915, true, 221305584, 11, 3273275566548),
   (195954, true, 263538, 1, 90465408)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints985

#print axioms CongruentPoints985.on_curve
#print axioms CongruentPoints985.indep
#print axioms CongruentPoints985.count
