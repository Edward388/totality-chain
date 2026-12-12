/-
  bsd/CongruentPoints534.lean — T39 goal G779: points for congruent curves in 105601–105800 with Tunnell A = 2B
  (n = 105618, 105623, 105638, 105655, 105658, 105661, 105679, 105717, 105735, 105763, 105769, 105783, 105798), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints534
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (105618, true, 272832, 1, 131397840),
   (105623, true, 115885225, 17, 1203448372440),
   (105638, true, 2000033, 4, 1512182385),
   (105655, true, 21184525102225, 10673, 80241171606503058900),
   (105658, false, 51842, 1, 20962200),
   (105661, true, 80661684004225, 14274, 698159180535491561255),
   (105679, true, 142129, 1, 35830080),
   (105717, true, 2522539968, 73, 123494289923160),
   (105735, true, 474721, 1, 318866444),
   (105763, true, 8613725, 1, 25278643440),
   (105769, true, 196738337143253293609, 43092720, 159073936420033650100231581227),
   (105783, true, 361466220430225, 24486, 6765675860108369931985),
   (105798, true, 78820391650, 163, 22114724488536680)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints534

#print axioms CongruentPoints534.on_curve
#print axioms CongruentPoints534.indep
#print axioms CongruentPoints534.count
