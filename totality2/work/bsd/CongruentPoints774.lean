/-
  bsd/CongruentPoints774.lean — T39 goal G848: points for congruent curves in 153601–153800 with Tunnell A = 2B
  (n = 153614, 153649, 153655, 153665, 153677, 153681, 153695, 153697, 153745, 153777, 153798), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints774
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (153614, true, 299538, 1, 140737968),
   (153649, true, 6822716393089, 2231, 17708850028497768240),
   (153655, true, 47817436, 13, 277651942134),
   (153665, false, 784, 1, 4302564),
   (153677, false, 15785711, 60, 2197184798087),
   (153681, true, 467313, 1, 301687848),
   (153695, true, 16434452655, 263, 1606684360148400),
   (153697, false, 627264, 25, 76078392984),
   (153745, false, 7056, 1, 12900972),
   (153777, false, 2340975, 79, 1468394207280),
   (153798, false, 15123, 1, 18821745)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints774

#print axioms CongruentPoints774.on_curve
#print axioms CongruentPoints774.indep
#print axioms CongruentPoints774.count
