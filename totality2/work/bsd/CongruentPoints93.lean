/-
  bsd/CongruentPoints93.lean — T39 goal G147: points for congruent curves in 17401–17600 with Tunnell A = 2B
  (n = 17401, 17402, 17418, 17422, 17430, 17435, 17446, 17458, 17459, 17473, 17485, 17490, 17498, 17510, 17511, 17521, 17526, 17561, 17565, 17570, 17574, 17589), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints93
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (17401, true, 8077725035107225, 316032, 708992414482389359561405),
   (17402, true, 19602, 1, 1263240),
   (17418, true, 53868, 1, 11830860),
   (17422, true, 239883518, 37, 3696947703120),
   (17430, true, 7812126, 5, 21801039624),
   (17435, true, 22275, 1, 2069100),
   (17446, true, 4976062642681, 6744, 10958118914425626125),
   (17458, false, 22743, 2, 9957045),
   (17459, true, 628849, 6, 16030495),
   (17473, true, 19743948337, 962, 1591868650591935),
   (17485, true, 72361, 2, 4992909),
   (17490, true, 70225, 2, 1615175),
   (17498, true, 42079861543075225, 1291716, 6216303585962398997890115),
   (17510, true, 901765, 3, 843150275),
   (17511, true, 201601, 3, 56448280),
   (17521, false, 9583, 1, 1435896),
   (17526, false, 122567, 6, 216679987),
   (17561, false, 13689, 1, 1287000),
   (17565, false, 1815, 2, 2992275),
   (17570, true, 6509405, 19, 3733722825),
   (17574, false, 14400, 1, 1208880),
   (17589, false, 1250273475, 527, 166975595002260)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 22 := rfl

end CongruentPoints93

#print axioms CongruentPoints93.on_curve
#print axioms CongruentPoints93.indep
#print axioms CongruentPoints93.count
