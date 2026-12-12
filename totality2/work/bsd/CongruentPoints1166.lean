/-
  bsd/CongruentPoints1166.lean — T39 goal G902: points for congruent curves in 232001–232200 with Tunnell A = 2B
  (n = 232070, 232071, 232190), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1166
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (232070, false, 33620, 1, 42102900),
   (232071, true, 309729, 1, 114157260),
   (232190, false, 7719031, 10, 60840551547)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 3 := rfl

end CongruentPoints1166

#print axioms CongruentPoints1166.on_curve
#print axioms CongruentPoints1166.indep
#print axioms CongruentPoints1166.count
