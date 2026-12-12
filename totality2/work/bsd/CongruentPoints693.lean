/-
  bsd/CongruentPoints693.lean — T39 goal G840: points for congruent curves in 137401–137600 with Tunnell A = 2B
  (n = 137402, 137410, 137429, 137451, 137470, 137514, 137535, 137555, 137571), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints693
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (137402, false, 29767, 2, 94685325),
   (137410, true, 3192140, 1, 5697969900),
   (137429, true, 137853, 1, 4011252),
   (137451, false, 10443, 1, 14005656),
   (137470, true, 985767280, 7, 30949344735000),
   (137514, true, 4615104, 5, 6614597808),
   (137535, true, 20811933735, 43, 3002176547422200),
   (137555, true, 167445, 1, 39070500),
   (137571, true, 52323292, 19, 119144135726)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints693

#print axioms CongruentPoints693.on_curve
#print axioms CongruentPoints693.indep
#print axioms CongruentPoints693.count
