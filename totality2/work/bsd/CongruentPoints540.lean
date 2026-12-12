/-
  bsd/CongruentPoints540.lean — T39 goal G780: points for congruent curves in 106801–107000 with Tunnell A = 2B
  (n = 106826, 106831, 106834, 106845, 106854, 106882, 106889, 106910, 106921, 106935, 106945, 106951, 106971, 106981, 106995), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints540
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (106826, true, 37431198, 13, 200610602808),
   (106831, false, 35344, 1, 18953220),
   (106834, false, 773150, 3, 502606720),
   (106845, true, 8953611, 5, 25571513016),
   (106854, false, 555458, 9, 6437321864),
   (106882, false, 10082, 1, 10684080),
   (106889, true, 289161, 1, 144479040),
   (106910, false, 1108890, 11, 13572081000),
   (106921, false, 104329, 1, 7558200),
   (106935, true, 185988961501729, 12136, 2527365336935049640783),
   (106945, true, 6108805345, 166, 418225300025175),
   (106951, true, 1221025, 1, 1344046860),
   (106971, true, 504703680625, 1914, 225953256690466975),
   (106981, true, 56378987, 11, 412017636996),
   (106995, true, 108045, 1, 4939200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints540

#print axioms CongruentPoints540.on_curve
#print axioms CongruentPoints540.indep
#print axioms CongruentPoints540.count
