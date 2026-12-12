/-
  bsd/CongruentPoints880.lean — T39 goal G873: points for congruent curves in 174801–175000 with Tunnell A = 2B
  (n = 174835, 174838, 174839, 174865, 174867, 174894, 174926, 174986), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints880
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (174835, true, 1582846225, 86, 36318871321425),
   (174838, true, 6885676, 5, 13961199924),
   (174839, true, 108565228016, 59, 35770853189235780),
   (174865, true, 727609, 1, 602460252),
   (174867, false, 426730128, 79, 20749531158180),
   (174894, false, 6132002, 11, 50155447888),
   (174926, true, 102681562, 3, 1040369586184),
   (174986, true, 201898, 1, 45252528)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints880

#print axioms CongruentPoints880.on_curve
#print axioms CongruentPoints880.indep
#print axioms CongruentPoints880.count
