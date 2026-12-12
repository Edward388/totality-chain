/-
  bsd/CongruentPoints754.lean — T39 goal G846: points for congruent curves in 149601–149800 with Tunnell A = 2B
  (n = 149606, 149611, 149630, 149669, 149674, 149685, 149710, 149726, 149739, 149795), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints754
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (149606, true, 179056, 1, 41630520),
   (149611, true, 5727964, 1, 13704153870),
   (149630, false, 87547850, 31, 1067328997800),
   (149669, true, 10826309, 5, 33427035252),
   (149674, false, 21008162, 43, 1264801520472),
   (149685, false, 4335, 4, 157685625),
   (149710, false, 18490, 1, 20201400),
   (149726, false, 43, 1, 981819),
   (149739, false, 9458975, 12, 59594626385),
   (149795, true, 477405, 1, 313202400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints754

#print axioms CongruentPoints754.on_curve
#print axioms CongruentPoints754.indep
#print axioms CongruentPoints754.count
