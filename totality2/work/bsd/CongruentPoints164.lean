/-
  bsd/CongruentPoints164.lean — T39 goal G226: points for congruent curves in 31601–31800 with Tunnell A = 2B
  (n = 31609, 31614, 31619, 31622, 31623, 31641, 31655, 31665, 31679, 31681, 31686, 31710, 31717, 31719, 31735, 31746, 31749, 31759, 31773, 31778, 31785), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints164
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (31609, false, 484416, 5, 434538552),
   (31614, false, 319727231, 280, 43948238028353),
   (31619, true, 1084016971394569, 176182, 15153647816852459809245),
   (31622, true, 4304178, 7, 8330975640),
   (31623, true, 120977152, 51, 975761919440),
   (31641, false, 8193111, 23, 41778369360),
   (31655, true, 1677348765625, 4257, 2041381837572805000),
   (31665, true, 33135, 1, 1776600),
   (31679, true, 83521, 1, 22333920),
   (31681, false, 435600, 17, 6035991060),
   (31686, false, 69696, 5, 208316592),
   (31710, false, 4357815, 46, 139774652325),
   (31717, false, 204687, 8, 913688055),
   (31719, true, 1152457, 2, 1229671619),
   (31735, false, 23716, 1, 3247398),
   (31746, true, 99372, 1, 29683836),
   (31749, false, 87628911, 1358, 548091177799185),
   (31759, true, 256354458611329, 74905, 2950784085520326070392),
   (31773, false, 3565988, 13, 7581033550),
   (31778, true, 42253266258216049, 38310, 8685406812152734461991657),
   (31785, true, 70225, 1, 16594300)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 21 := rfl

end CongruentPoints164

#print axioms CongruentPoints164.on_curve
#print axioms CongruentPoints164.indep
#print axioms CongruentPoints164.count
