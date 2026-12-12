/-
  bsd/CongruentPoints1175.lean — T39 goal G902: points for congruent curves in 233801–234000 with Tunnell A = 2B
  (n = 233810, 233954, 233963, 233981), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1175
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (233810, true, 236007814, 25, 2847063406488),
   (233954, false, 2754, 1, 12276720),
   (233963, true, 68460575472134715769, 3210620, 566097416486463822992785019853),
   (233981, true, 23479731, 7, 99287280840)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 4 := rfl

end CongruentPoints1175

#print axioms CongruentPoints1175.on_curve
#print axioms CongruentPoints1175.indep
#print axioms CongruentPoints1175.count
