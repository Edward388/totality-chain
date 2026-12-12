/-
  bsd/CongruentPoints267.lean — T39 goal G339: points for congruent curves in 52201–52400 with Tunnell A = 2B
  (n = 52206, 52210, 52269, 52278, 52297, 52311, 52319, 52338, 52346, 52374, 52377, 52383), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints267
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (52206, true, 55594, 1, 4506040),
   (52210, false, 1643166, 11, 7819314048),
   (52269, true, 978177, 4, 501804801),
   (52278, false, 331350, 7, 1462158720),
   (52297, true, 2302153, 1, 3492120240),
   (52311, true, 70225, 1, 12415780),
   (52319, true, 113569, 1, 33969600),
   (52338, false, 278784, 25, 17270912736),
   (52346, false, 51842, 1, 1649928),
   (52374, false, 136325136, 55, 942490193112),
   (52377, true, 93799225, 6, 908261924635),
   (52383, true, 6628017, 7, 15732307800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints267

#print axioms CongruentPoints267.on_curve
#print axioms CongruentPoints267.indep
#print axioms CongruentPoints267.count
