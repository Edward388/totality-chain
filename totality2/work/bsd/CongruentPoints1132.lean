/-
  bsd/CongruentPoints1132.lean — T39 goal G898: points for congruent curves in 225201–225400 with Tunnell A = 2B
  (n = 225205, 225214, 225230, 225231, 225295, 225301, 225321, 225331, 225335, 225379), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1132
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (225205, true, 85255767894025, 18318, 364470813623138664925),
   (225214, true, 25274641150, 303, 2310864514465760),
   (225230, true, 2237805, 1, 3330599775),
   (225231, true, 29204953, 1, 157823566012),
   (225295, true, 422038626025, 102, 274171054560762925),
   (225301, true, 111073393, 6, 1167492433823),
   (225321, false, 494818368, 173, 149604448116024),
   (225331, false, 5862267071, 180, 333164401960033),
   (225335, true, 308585805025, 231, 171290775243087100),
   (225379, true, 8518846172, 133, 694852755909234)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1132

#print axioms CongruentPoints1132.on_curve
#print axioms CongruentPoints1132.indep
#print axioms CongruentPoints1132.count
