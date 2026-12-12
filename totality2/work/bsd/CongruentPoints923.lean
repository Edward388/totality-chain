/-
  bsd/CongruentPoints923.lean — T39 goal G877: points for congruent curves in 183401–183600 with Tunnell A = 2B
  (n = 183427, 183430, 183441, 183463, 183486, 183489, 183495, 183570, 183579), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints923
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (183427, true, 238182433, 36, 228604216015),
   (183430, false, 3968064, 5, 4578815184),
   (183441, false, 23893343, 28, 693223257329),
   (183463, true, 63899959125025, 9731, 491560038580816958880),
   (183486, false, 1494006, 5, 5301140472),
   (183489, true, 2345201932471225, 113033, 3079406754592018782020),
   (183495, true, 8124147383521, 5229, 18212758513827291856),
   (183570, false, 890420, 27, 126274912300),
   (183579, true, 200475, 1, 36067680)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints923

#print axioms CongruentPoints923.on_curve
#print axioms CongruentPoints923.indep
#print axioms CongruentPoints923.count
