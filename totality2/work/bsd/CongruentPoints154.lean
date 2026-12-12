/-
  bsd/CongruentPoints154.lean — T39 goal G215: points for congruent curves in 29601–29800 with Tunnell A = 2B
  (n = 29605, 29614, 29631, 29639, 29641, 29670, 29679, 29710, 29711, 29726, 29731, 29733, 29751, 29786, 29789, 29794), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints154
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (29605, true, 32805, 1, 2559600),
   (29614, true, 811801, 4, 593916675),
   (29631, true, 907137, 2, 856584729),
   (29639, true, 1918225, 7, 1735609980),
   (29641, true, 137311266204121, 28441, 1584292904037725810760),
   (29670, false, 1540494, 47, 81324850104),
   (29679, true, 579121, 1, 440131960),
   (29710, false, 28090, 1, 1621800),
   (29711, true, 1151329, 6, 457157015),
   (29726, false, 1571303, 18, 11911140899),
   (29731, true, 16336333, 23, 17855189352),
   (29733, false, 4284068, 23, 31324516370),
   (29751, true, 1573983, 1, 1974342348),
   (29786, false, 128493306, 527, 93760792794480),
   (29789, true, 37292334495025, 6118, 227632963321407567615),
   (29794, false, 7744, 1, 2531760)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints154

#print axioms CongruentPoints154.on_curve
#print axioms CongruentPoints154.indep
#print axioms CongruentPoints154.count
