/-
  bsd/CongruentPoints758.lean — T39 goal G847: points for congruent curves in 150401–150600 with Tunnell A = 2B
  (n = 150414, 150415, 150447, 150465, 150470, 150501, 150510, 150519, 150535, 150545, 150546, 150574, 150585, 150591), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints758
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (150414, true, 1112364, 1, 1162420380),
   (150415, false, 4489, 1, 10073316),
   (150447, false, 27753, 1, 24633180),
   (150465, true, 24940085940025, 2438, 124470807617028839525),
   (150470, true, 27611245, 9, 130187020175),
   (150501, false, 150212, 1, 3613078),
   (150510, false, 13076409140, 947, 15362502148040300),
   (150519, false, 42538713, 149, 21793191917364),
   (150535, true, 175329, 1, 37637292),
   (150545, true, 2755198497146241721, 258066, 4573266014663238968795789531),
   (150546, false, 11154, 1, 15855840),
   (150574, false, 482217422, 431, 614131574533008),
   (150585, true, 6188182225, 199, 130034329003700),
   (150591, false, 263099375, 263, 168900851457800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints758

#print axioms CongruentPoints758.on_curve
#print axioms CongruentPoints758.indep
#print axioms CongruentPoints758.count
