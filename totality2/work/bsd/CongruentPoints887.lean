/-
  bsd/CongruentPoints887.lean — T39 goal G874: points for congruent curves in 176201–176400 with Tunnell A = 2B
  (n = 176226, 176263, 176273, 176295, 176330, 176345, 176358, 176365, 176379, 176385), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints887
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (176226, true, 188922, 1, 29594376),
   (176263, true, 13804653221172025, 240534, 1093190010433498478614555),
   (176273, false, 5503937, 9, 30908330360),
   (176295, true, 176505, 1, 3616200),
   (176330, true, 4596606, 5, 2792201496),
   (176345, true, 11458610893249, 5665, 33727137078868327068),
   (176358, true, 1266993, 2, 1184638455),
   (176365, true, 176435, 1, 2087400),
   (176379, true, 201243, 1, 43468488),
   (176385, true, 17141415, 1, 70965458100)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints887

#print axioms CongruentPoints887.on_curve
#print axioms CongruentPoints887.indep
#print axioms CongruentPoints887.count
