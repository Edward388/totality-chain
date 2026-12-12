/-
  bsd/CongruentPoints645.lean — T39 goal G831: points for congruent curves in 127801–128000 with Tunnell A = 2B
  (n = 127803, 127806, 127831, 127855, 127857, 127865, 127891, 127901, 127906, 127918, 127941, 127970, 127983, 127990), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints645
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (127803, true, 165997, 1, 43159220),
   (127806, false, 6494303654, 321, 923254726120840),
   (127831, false, 23716, 5, 492135798),
   (127855, true, 12426647271025, 9313, 19770083948033788200),
   (127857, true, 691932, 1, 565654410),
   (127865, false, 5399931015, 242, 381234917197125),
   (127891, true, 126046000534441, 11932, 1400278083065598985365),
   (127901, true, 262255036, 45, 667108441034),
   (127906, true, 148862, 1, 29383536),
   (127918, true, 2795968, 1, 4670284080),
   (127941, false, 2304324, 17, 56018867850),
   (127970, true, 7400150, 1, 20127778200),
   (127983, true, 307573395649, 1550, 4222249278009607),
   (127990, true, 259210, 1, 114760800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints645

#print axioms CongruentPoints645.on_curve
#print axioms CongruentPoints645.indep
#print axioms CongruentPoints645.count
