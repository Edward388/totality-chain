/-
  bsd/CongruentPoints358.lean — T39 goal G502: points for congruent curves in 70401–70600 with Tunnell A = 2B
  (n = 70445, 70455, 70491, 70494, 70505, 70510, 70530, 70546, 70561, 70577, 70590), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints358
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (70445, true, 457820341856850625, 1237798, 301040889285144473958509625),
   (70455, true, 859551, 1, 794225124),
   (70491, false, 35643, 1, 11481624),
   (70494, true, 2432336725, 33, 119899986073595),
   (70505, true, 215100, 1, 94249650),
   (70510, true, 9513900, 1, 29344448100),
   (70530, true, 6940830, 7, 15857992800),
   (70546, true, 114025072, 1, 1217588253336),
   (70561, true, 121435481, 40, 492906617379),
   (70577, true, 371876773489, 175, 226772947902899112),
   (70590, true, 20442864, 5, 92084880888)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints358

#print axioms CongruentPoints358.on_curve
#print axioms CongruentPoints358.indep
#print axioms CongruentPoints358.count
