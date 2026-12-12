/-
  bsd/CongruentPoints488.lean — T39 goal G734: points for congruent curves in 96401–96600 with Tunnell A = 2B
  (n = 96406, 96414, 96418, 96439, 96441, 96447, 96459, 96501, 96503, 96585, 96594, 96599), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints488
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (96406, false, 23610483, 17, 71874548031),
   (96414, false, 6627, 1, 7830153),
   (96418, false, 121250, 23, 17760428400),
   (96439, true, 1392489, 1, 1639244040),
   (96441, true, 975207, 1, 958321224),
   (96447, false, 47775, 1, 18312840),
   (96459, false, 68651, 69, 120327353740),
   (96501, true, 6925426432, 59, 575649698822704),
   (96503, true, 2482759, 5, 923586348),
   (96585, false, 42135, 1, 17839800),
   (96594, false, 1088, 1, 3185936),
   (96599, true, 217481389801, 1090, 86149908256294701)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints488

#print axioms CongruentPoints488.on_curve
#print axioms CongruentPoints488.indep
#print axioms CongruentPoints488.count
