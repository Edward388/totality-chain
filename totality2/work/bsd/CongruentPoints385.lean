/-
  bsd/CongruentPoints385.lean — T39 goal G589: points for congruent curves in 75801–76000 with Tunnell A = 2B
  (n = 75822, 75823, 75826, 75831, 75835, 75838, 75855, 75866, 75894, 75899, 75918, 75922, 75923, 75946, 75961, 75966, 75981, 75985, 75990), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints385
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (75822, false, 73947, 1, 4556925),
   (75823, true, 3256414225, 28, 185796312796935),
   (75826, true, 3759282, 7, 1109500944),
   (75831, false, 161, 5, 24054688),
   (75835, true, 79431725, 13, 698655535800),
   (75838, false, 86802999311, 1440, 38634134414664887),
   (75855, false, 837225, 37, 95015539800),
   (75866, false, 138679807, 44, 569736310017),
   (75894, true, 77077, 1, 3734731),
   (75899, false, 1633284, 5, 1234309014),
   (75918, false, 56454, 5, 450754344),
   (75922, true, 80964268, 9, 726413135140),
   (75923, true, 56404188, 13, 412504609230),
   (75946, true, 343408, 1, 196257672),
   (75961, true, 232965502225, 1561, 68280438273119820),
   (75966, true, 97751874, 31, 642723792480),
   (75981, true, 171957, 1, 63968004),
   (75985, true, 211185, 1, 90550200),
   (75990, true, 4056525, 7, 3241901025)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 19 := rfl

end CongruentPoints385

#print axioms CongruentPoints385.on_curve
#print axioms CongruentPoints385.indep
#print axioms CongruentPoints385.count
