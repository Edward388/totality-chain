/-
  bsd/CongruentPoints1101.lean — T39 goal G895: points for congruent curves in 219001–219200 with Tunnell A = 2B
  (n = 219055, 219107, 219118, 219146, 219153, 219174), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1101
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (219055, true, 12200487280, 9, 1347613352514100),
   (219107, true, 357532, 1, 168933870),
   (219118, true, 652082, 1, 495947760),
   (219146, false, 118579, 35, 92442884031),
   (219153, false, 1077066177, 421, 1274282680043340),
   (219174, false, 342726, 7, 6284017440)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints1101

#print axioms CongruentPoints1101.on_curve
#print axioms CongruentPoints1101.indep
#print axioms CongruentPoints1101.count
