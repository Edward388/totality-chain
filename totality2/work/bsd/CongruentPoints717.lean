/-
  bsd/CongruentPoints717.lean — T39 goal G843: points for congruent curves in 142201–142400 with Tunnell A = 2B
  (n = 142222, 142230, 142265, 142270, 142278, 142287, 142311, 142313, 142330, 142339, 142361, 142370, 142393), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints717
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (142222, true, 142578, 1, 3802080),
   (142230, true, 5001414, 5, 7865838288),
   (142265, true, 1755625, 3, 1591563500),
   (142270, false, 1161620, 3, 580544900),
   (142278, true, 3666522, 1, 7015428720),
   (142287, true, 390225, 1, 226983240),
   (142311, false, 93639, 1, 32792760),
   (142313, true, 13156536186783025, 292862, 563207470322803322174655),
   (142330, true, 9422246, 7, 19447515744),
   (142339, true, 1349797, 1, 1559460756),
   (142361, true, 122757824229769, 22589, 1096416587117390091300),
   (142370, false, 72220414, 25, 441735787584),
   (142393, false, 169788047, 36, 942109629175)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints717

#print axioms CongruentPoints717.on_curve
#print axioms CongruentPoints717.indep
#print axioms CongruentPoints717.count
