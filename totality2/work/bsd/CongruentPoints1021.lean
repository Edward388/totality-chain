/-
  bsd/CongruentPoints1021.lean — T39 goal G887: points for congruent curves in 203001–203200 with Tunnell A = 2B
  (n = 203073, 203095, 203099, 203149, 203181, 203182, 203190), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1021
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (203073, true, 587248, 1, 422257220),
   (203095, true, 9437500, 1, 28985771250),
   (203099, true, 1266993, 2, 1094380287),
   (203149, false, 179776, 1, 40112520),
   (203181, true, 60492525, 11, 429884079660),
   (203182, true, 1574350, 1, 1958865840),
   (203190, true, 204490, 1, 10410400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints1021

#print axioms CongruentPoints1021.on_curve
#print axioms CongruentPoints1021.indep
#print axioms CongruentPoints1021.count
