/-
  bsd/CongruentPoints871.lean — T39 goal G872: points for congruent curves in 173001–173200 with Tunnell A = 2B
  (n = 173014, 173054, 173085, 173090, 173130, 173149, 173173, 173190), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints871
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (173014, false, 205213338, 179, 79358294535696),
   (173054, true, 7746928, 3, 21121999192),
   (173085, false, 171875, 1, 8470000),
   (173090, true, 2426110, 1, 3769273200),
   (173130, false, 150, 1, 2120400),
   (173149, true, 897288665119729, 71610, 3876642727880034169567),
   (173173, false, 2371600, 13, 44921779980),
   (173190, false, 252810, 13, 14716022400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints871

#print axioms CongruentPoints871.on_curve
#print axioms CongruentPoints871.indep
#print axioms CongruentPoints871.count
