/-
  bsd/CongruentPoints364.lean — T39 goal G520: points for congruent curves in 71601–71800 with Tunnell A = 2B
  (n = 71610, 71621, 71630, 71645, 71654, 71655, 71659, 71689, 71695, 71743, 71759, 71791), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints364
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (71610, true, 80850, 1, 10672200),
   (71621, true, 27430843, 3, 143627893948),
   (71630, true, 6543125, 1, 16736005125),
   (71645, true, 129605, 1, 38881500),
   (71654, true, 261382, 1, 128513616),
   (71655, true, 36734365680, 689, 2657934781193700),
   (71659, true, 97459474225, 182, 30416360914857345),
   (71689, true, 80937, 1, 10688376),
   (71695, true, 25126516480, 511, 2656523662088400),
   (71743, true, 199674028801, 1435, 60024469063014924),
   (71759, true, 485809, 1, 334894560),
   (71791, false, 462367, 7, 2371238808)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints364

#print axioms CongruentPoints364.on_curve
#print axioms CongruentPoints364.indep
#print axioms CongruentPoints364.count
