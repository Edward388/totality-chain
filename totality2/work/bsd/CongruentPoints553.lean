/-
  bsd/CongruentPoints553.lean — T39 goal G781: points for congruent curves in 109401–109600 with Tunnell A = 2B
  (n = 109406, 109409, 109415, 109442, 109445, 109459, 109473, 109499, 109513, 109527, 109549, 109571, 109585, 109590), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints553
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (109406, false, 2651891, 5, 1090607727),
   (109409, true, 776042950489, 2202, 498960827239465045),
   (109415, true, 1234375, 3, 826932500),
   (109442, false, 57600, 1, 22333920),
   (109445, true, 31873275, 17, 22208083800),
   (109459, false, 5491, 1, 8100840),
   (109473, true, 100339824, 5, 1004727742668),
   (109499, false, 22132620143, 624, 5421449380762169),
   (109513, true, 360937, 1, 206621640),
   (109527, false, 2265252, 7, 7322686470),
   (109549, false, 68651, 1, 22368060),
   (109571, true, 216293, 1, 86729412),
   (109585, true, 255025, 1, 116291400),
   (109590, true, 789610, 1, 694856800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints553

#print axioms CongruentPoints553.on_curve
#print axioms CongruentPoints553.indep
#print axioms CongruentPoints553.count
