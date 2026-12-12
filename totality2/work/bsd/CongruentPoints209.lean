/-
  bsd/CongruentPoints209.lean — T39 goal G275: points for congruent curves in 40601–40800 with Tunnell A = 2B
  (n = 40606, 40629, 40630, 40645, 40651, 40710, 40711, 40745, 40754, 40774), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints209
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (40606, true, 152944, 1, 57666840),
   (40629, true, 56921229, 7, 429186066660),
   (40630, true, 6332330, 7, 15126722400),
   (40645, true, 90114883045, 1467, 6503848321078900),
   (40651, true, 2588573, 1, 4164252612),
   (40710, true, 1023414, 5, 108774288),
   (40711, true, 376815843945025, 56446, 6867620125732229505465),
   (40745, true, 650905, 3, 433871900),
   (40754, true, 10127369, 8, 31141659675),
   (40774, true, 11878346870133241, 405728, 1068102433741913418240525)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints209

#print axioms CongruentPoints209.on_curve
#print axioms CongruentPoints209.indep
#print axioms CongruentPoints209.count
