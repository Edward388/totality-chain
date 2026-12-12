/-
  bsd/CongruentPoints829.lean — T39 goal G859: points for congruent curves in 164601–164800 with Tunnell A = 2B
  (n = 164630, 164638, 164671, 164697, 164703, 164710, 164761), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints829
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (164630, true, 520771506025, 798, 368118291270349675),
   (164638, true, 195938, 1, 47025120),
   (164671, true, 564807403268329, 26499, 13138717840650149012200),
   (164697, false, 18956223, 179, 22975493729760),
   (164703, true, 1792252, 3, 1348669630),
   (164710, true, 1498861, 3, 271293841),
   (164761, true, 117643473025, 253, 40188301261413240)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints829

#print axioms CongruentPoints829.on_curve
#print axioms CongruentPoints829.indep
#print axioms CongruentPoints829.count
