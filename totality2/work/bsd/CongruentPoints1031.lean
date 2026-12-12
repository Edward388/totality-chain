/-
  bsd/CongruentPoints1031.lean — T39 goal G888: points for congruent curves in 205001–205200 with Tunnell A = 2B
  (n = 205010, 205030, 205062, 205081, 205086, 205145, 205179), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1031
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (205010, true, 1303210, 1, 1469197800),
   (205030, true, 206045, 1, 9272025),
   (205062, false, 2102100, 23, 157248311220),
   (205081, false, 190969, 1, 32670120),
   (205086, true, 210786, 1, 22353120),
   (205145, true, 1221025, 2, 999124425),
   (205179, true, 1522014169, 58, 52921540820395)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints1031

#print axioms CongruentPoints1031.on_curve
#print axioms CongruentPoints1031.indep
#print axioms CongruentPoints1031.count
