/-
  bsd/CongruentPoints235.lean — T39 goal G305: points for congruent curves in 45801–46000 with Tunnell A = 2B
  (n = 45845, 45849, 45866, 45870, 45879, 45885, 45901, 45903, 45910, 45917, 45929, 45942, 45949, 45966, 45978), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints235
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (45845, true, 379631127015625, 57814, 6767440604116179631875),
   (45849, true, 922983, 1, 885633552),
   (45866, true, 167884, 1, 66171300),
   (45870, true, 13553100, 1, 49894821900),
   (45879, true, 149981881330681, 54242, 800604143364167087365),
   (45885, true, 1220541, 1, 1347477264),
   (45901, true, 138012093, 41, 1344281976072),
   (45903, true, 185328, 1, 77297220),
   (45910, true, 7174090, 1, 19215042000),
   (45917, false, 357604, 5, 652300194),
   (45929, true, 375883026649, 1734, 214334705447285995),
   (45942, true, 5621850, 11, 1987886160),
   (45949, true, 165176326341399025, 990318, 64584165106505656186314335),
   (45966, false, 23661243, 61, 823984901811),
   (45978, true, 1664617, 6, 228027115)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints235

#print axioms CongruentPoints235.on_curve
#print axioms CongruentPoints235.indep
#print axioms CongruentPoints235.count
