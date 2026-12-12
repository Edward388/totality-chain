/-
  bsd/CongruentPoints1200.lean — T39 goal G905: points for congruent curves in 238801–239000 with Tunnell A = 2B
  (n = 238810, 238866, 238871, 238931, 238935, 238998), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1200
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (238810, true, 33745690, 9, 160629484400),
   (238866, false, 164738, 11, 11730851776),
   (238871, true, 272923701241, 915, 97023914171621164),
   (238931, false, 537103, 368, 23713569268809),
   (238935, true, 929996318297281, 7381, 28358241605279708691896),
   (238998, true, 2462448, 1, 3845876760)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints1200

#print axioms CongruentPoints1200.on_curve
#print axioms CongruentPoints1200.indep
#print axioms CongruentPoints1200.count
