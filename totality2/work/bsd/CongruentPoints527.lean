/-
  bsd/CongruentPoints527.lean — T39 goal G779: points for congruent curves in 104201–104400 with Tunnell A = 2B
  (n = 104230, 104234, 104235, 104255, 104262, 104295, 104351, 104390, 104397), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints527
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (104230, false, 2606420, 23, 88917007500),
   (104234, true, 137035638, 31, 1094701581072),
   (104235, false, 27735, 2, 69282675),
   (104255, true, 71135824369, 826, 228074439449697),
   (104262, true, 446988, 1, 290600100),
   (104295, true, 126270169, 33, 620009835328),
   (104351, true, 121801, 1, 21924180),
   (104390, true, 178750, 1, 61347000),
   (104397, false, 2221796, 5, 2041225858)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints527

#print axioms CongruentPoints527.on_curve
#print axioms CongruentPoints527.indep
#print axioms CongruentPoints527.count
