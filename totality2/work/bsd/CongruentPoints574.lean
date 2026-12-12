/-
  bsd/CongruentPoints574.lean — T39 goal G784: points for congruent curves in 113601–113800 with Tunnell A = 2B
  (n = 113609, 113610, 113646, 113685, 113687, 113693, 113705, 113711, 113718, 113734, 113761), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints574
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (113609, true, 13344409, 7, 44302853400),
   (113610, true, 151725, 1, 39171825),
   (113646, true, 172302, 1, 53758224),
   (113685, true, 463485, 1, 305900100),
   (113687, true, 20674126225, 129, 2960156870981540),
   (113693, true, 331875, 1, 179619600),
   (113705, false, 108900, 1, 10792650),
   (113711, true, 49724094121, 295, 10866134448787956),
   (113718, false, 1016738, 3, 118101320),
   (113734, true, 83109697, 24, 466238467871),
   (113761, true, 272096406669025, 46368, 1966653797495681061935)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints574

#print axioms CongruentPoints574.on_curve
#print axioms CongruentPoints574.indep
#print axioms CongruentPoints574.count
