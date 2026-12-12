/-
  bsd/CongruentPoints456.lean — T39 goal G693: points for congruent curves in 90001–90200 with Tunnell A = 2B
  (n = 90015, 90029, 90074, 90121, 90161, 90174), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints456
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (90015, false, 524535, 8, 4155032475),
   (90029, true, 4980357, 7, 5158647516),
   (90074, true, 159297572641, 1328, 4746357953726415),
   (90121, true, 3548582636340361, 173400, 136490205275299585696859),
   (90161, false, 1483524, 5, 2066937474),
   (90174, false, 28322, 1, 14407568)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints456

#print axioms CongruentPoints456.on_curve
#print axioms CongruentPoints456.indep
#print axioms CongruentPoints456.count
