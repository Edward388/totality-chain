/-
  bsd/CongruentPoints1103.lean — T39 goal G895: points for congruent curves in 219401–219600 with Tunnell A = 2B
  (n = 219413, 219414, 219459, 219485, 219526, 219545, 219549), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1103
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (219413, true, 3380776484358025, 74594, 183308338280975798307555),
   (219414, false, 68219906, 35, 2147318291672),
   (219459, false, 408810479, 520, 1199805330231431),
   (219485, false, 18358484191, 368, 3167345854454223),
   (219526, false, 5776, 1, 16678200),
   (219545, true, 9640294225, 22, 946474787418225),
   (219549, true, 54206727936, 169, 12535868460249360)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints1103

#print axioms CongruentPoints1103.on_curve
#print axioms CongruentPoints1103.indep
#print axioms CongruentPoints1103.count
