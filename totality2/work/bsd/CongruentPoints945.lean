/-
  bsd/CongruentPoints945.lean — T39 goal G879: points for congruent curves in 187801–188000 with Tunnell A = 2B
  (n = 187831, 187833, 187845, 187849, 187859, 187869, 187935, 187937, 187978, 187979), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints945
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (187831, false, 131383, 1, 48655824),
   (187833, true, 48676848, 13, 257461805700),
   (187845, true, 3200521, 2, 5565706019),
   (187849, true, 857342714887824841, 1649915, 637171119951792111090532764),
   (187859, false, 1252503, 4, 3057916491),
   (187869, false, 126852, 1, 49355658),
   (187935, true, 55353615, 11, 375473857500),
   (187937, true, 1458937858225, 1303, 1719537802677043440),
   (187978, true, 1649571562, 23, 66875369468160),
   (187979, true, 5592059, 5, 7167215748)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints945

#print axioms CongruentPoints945.on_curve
#print axioms CongruentPoints945.indep
#print axioms CongruentPoints945.count
