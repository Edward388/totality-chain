/-
  bsd/CongruentPoints523.lean — T39 goal G772: points for congruent curves in 103401–103600 with Tunnell A = 2B
  (n = 103411, 103415, 103495, 103530, 103555, 103558, 103566, 103571), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints523
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (103411, true, 114754556, 5, 1228979576454),
   (103415, true, 281385, 1, 138816600),
   (103495, true, 168508075120, 933, 58455941860616300),
   (103530, true, 7291470, 1, 19686969000),
   (103555, true, 111005, 1, 13320600),
   (103558, false, 27508, 1, 16558620),
   (103566, true, 166044178, 33, 1570303245232),
   (103571, true, 2640929736060529, 112468, 117841304212300710728055)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints523

#print axioms CongruentPoints523.on_curve
#print axioms CongruentPoints523.indep
#print axioms CongruentPoints523.count
