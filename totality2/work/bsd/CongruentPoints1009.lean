/-
  bsd/CongruentPoints1009.lean — T39 goal G886: points for congruent curves in 200601–200800 with Tunnell A = 2B
  (n = 200658, 200746, 200767, 200777), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1009
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (200658, true, 254400, 1, 78876720),
   (200746, true, 349804, 1, 169429260),
   (200767, true, 3268967, 1, 5899228140),
   (200777, true, 2008204969, 100, 1872960724203)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 4 := rfl

end CongruentPoints1009

#print axioms CongruentPoints1009.on_curve
#print axioms CongruentPoints1009.indep
#print axioms CongruentPoints1009.count
