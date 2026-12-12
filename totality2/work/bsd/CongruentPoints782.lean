/-
  bsd/CongruentPoints782.lean — T39 goal G851: points for congruent curves in 155201–155400 with Tunnell A = 2B
  (n = 155210, 155213, 155245, 155271, 155274, 155285, 155290, 155305, 155309, 155390), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints782
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (155210, true, 2350726, 3, 2898780976),
   (155213, true, 2544619835850625, 24794, 128271103373116107620775),
   (155245, true, 167445, 1, 25674900),
   (155271, true, 118854890952904129, 96018, 40972652893865564223322105),
   (155274, true, 752703203380969, 67488, 7070051406095740593035),
   (155285, false, 100589840, 27, 520812386900),
   (155290, false, 32400, 13, 4723918200),
   (155305, true, 36162727225, 482, 461854042616475),
   (155309, true, 499059, 1, 335049000),
   (155390, true, 16428249, 10, 21610258557)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints782

#print axioms CongruentPoints782.on_curve
#print axioms CongruentPoints782.indep
#print axioms CongruentPoints782.count
