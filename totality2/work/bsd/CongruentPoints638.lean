/-
  bsd/CongruentPoints638.lean — T39 goal G831: points for congruent curves in 126401–126600 with Tunnell A = 2B
  (n = 126474, 126497, 126498, 126501, 126511, 126569, 126579), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints638
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (126474, true, 27202365184, 175, 4440811067753248),
   (126497, true, 39753025, 17, 98455450080),
   (126498, true, 3171174, 5, 418594968),
   (126501, false, 12444629, 11, 31438836100),
   (126511, false, 6769133712, 317, 885355316654292),
   (126569, true, 11402181961, 287, 493064449573800),
   (126579, false, 1774083, 7, 7916073696)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints638

#print axioms CongruentPoints638.on_curve
#print axioms CongruentPoints638.indep
#print axioms CongruentPoints638.count
