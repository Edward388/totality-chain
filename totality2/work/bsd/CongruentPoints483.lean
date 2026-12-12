/-
  bsd/CongruentPoints483.lean — T39 goal G728: points for congruent curves in 95401–95600 with Tunnell A = 2B
  (n = 95414, 95426, 95431, 95439, 95511, 95557, 95559, 95565, 95574, 95581, 95591), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints483
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (95414, false, 94864, 1, 3150840),
   (95426, true, 978960803602119361, 695856, 967528240938407527430230495),
   (95431, true, 60173795009329, 12804, 450725606425248518825),
   (95439, true, 28509117608449, 16397, 66333268541882615140),
   (95511, false, 64417311, 26, 35081753175),
   (95557, true, 2536604, 5, 1358351442),
   (95559, true, 25538117761863001, 324715, 3750094508057902307698876),
   (95565, false, 4845525, 13, 33913555200),
   (95574, true, 89552838, 11, 840363831792),
   (95581, true, 4446246426339978481, 6636690, 3015843854486919903910822879),
   (95591, true, 100793, 1, 10147368)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints483

#print axioms CongruentPoints483.on_curve
#print axioms CongruentPoints483.indep
#print axioms CongruentPoints483.count
