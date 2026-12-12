/-
  bsd/CongruentPoints537.lean — T39 goal G780: points for congruent curves in 106201–106400 with Tunnell A = 2B
  (n = 106205, 106210, 106262, 106282, 106289, 106343, 106358), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints537
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (106205, true, 2270046025, 58, 106808406731325),
   (106210, true, 1201850, 1, 1312420200),
   (106262, true, 35988540912025, 17682, 82994707156831938845),
   (106282, true, 280918, 1, 137823840),
   (106289, true, 4686252550651681, 208598, 51712621811377909967625),
   (106343, true, 3131544326689, 5005, 2913283183152682488),
   (106358, true, 466092, 1, 309809940)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints537

#print axioms CongruentPoints537.on_curve
#print axioms CongruentPoints537.indep
#print axioms CongruentPoints537.count
