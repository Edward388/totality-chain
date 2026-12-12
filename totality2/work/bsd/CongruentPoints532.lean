/-
  bsd/CongruentPoints532.lean — T39 goal G779: points for congruent curves in 105201–105400 with Tunnell A = 2B
  (n = 105202, 105213, 105217, 105222, 105233, 105259, 105266, 105294, 105315, 105346, 105355, 105357, 105367, 105369), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints532
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (105202, true, 5827698, 7, 6562117680),
   (105213, false, 10289828, 13, 46516437170),
   (105217, false, 83167, 1, 18586680),
   (105222, true, 5510878, 7, 4568154200),
   (105233, true, 1164214863, 17, 39710145580560),
   (105259, true, 117117, 1, 17573556),
   (105266, true, 188498, 1, 67888752),
   (105294, true, 947968, 3, 24054688),
   (105315, true, 1221025, 2, 1266390775),
   (105346, true, 189890027511985441, 518752, 81819856019356218596556495),
   (105355, false, 51984, 1, 20893236),
   (105357, true, 302806917, 41, 4273999471980),
   (105367, true, 6216534025, 191, 385210703503080),
   (105369, true, 1359897, 1, 1581071184)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints532

#print axioms CongruentPoints532.on_curve
#print axioms CongruentPoints532.indep
#print axioms CongruentPoints532.count
