/-
  bsd/CongruentPoints1013.lean — T39 goal G886: points for congruent curves in 201401–201600 with Tunnell A = 2B
  (n = 201426, 201455, 201495, 201498, 201526, 201585, 201590, 201597), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1013
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (201426, true, 57305697, 14, 314436359439),
   (201455, true, 877969, 1, 800707728),
   (201495, true, 61983571225, 412, 12869702579014525),
   (201498, false, 1829883, 61, 1014240100995),
   (201526, true, 577226, 1, 410953920),
   (201585, true, 235225, 1, 58791700),
   (201590, false, 421819, 5, 3261711171),
   (201597, false, 108900, 1, 55985490)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1013

#print axioms CongruentPoints1013.on_curve
#print axioms CongruentPoints1013.indep
#print axioms CongruentPoints1013.count
