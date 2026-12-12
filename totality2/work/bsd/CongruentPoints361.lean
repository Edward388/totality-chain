/-
  bsd/CongruentPoints361.lean — T39 goal G511: points for congruent curves in 71001–71200 with Tunnell A = 2B
  (n = 71026, 71043, 71049, 71070, 71079, 71093, 71111, 71113, 71131, 71142), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints361
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (71026, true, 40025650, 9, 250596130960),
   (71043, true, 154275, 1, 53788680),
   (71049, false, 507408, 17, 14621833116),
   (71070, true, 13346670, 13, 21262626000),
   (71079, true, 16513357596, 335, 1858036300215606),
   (71093, true, 28732957, 1, 154017175620),
   (71111, true, 213689, 1, 93150960),
   (71113, false, 10607527, 23, 117549667200),
   (71131, true, 101237124619, 135, 32208766516813528),
   (71142, true, 96192, 1, 20080080)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints361

#print axioms CongruentPoints361.on_curve
#print axioms CongruentPoints361.indep
#print axioms CongruentPoints361.count
