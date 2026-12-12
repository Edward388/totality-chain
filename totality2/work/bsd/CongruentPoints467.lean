/-
  bsd/CongruentPoints467.lean — T39 goal G709: points for congruent curves in 92201–92400 with Tunnell A = 2B
  (n = 92229, 92254, 92345, 92355), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints467
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (92229, true, 133563, 1, 35306208),
   (92254, true, 647044273, 36, 16175481690473),
   (92345, true, 778855, 1, 682512600),
   (92355, true, 457352599296, 1817, 230532507911181456)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 4 := rfl

end CongruentPoints467

#print axioms CongruentPoints467.on_curve
#print axioms CongruentPoints467.indep
#print axioms CongruentPoints467.count
