/-
  bsd/CongruentPoints72.lean — T39 goal G126: points for congruent curves in 13601–13800 with Tunnell A = 2B
  (n = 13601, 13610, 13629, 13630, 13631, 13634, 13639, 13677, 13685, 13695, 13706, 13709, 13715, 13746, 13785, 13795, 13799), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints72
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (13601, true, 125692, 3, 10118206),
   (13610, true, 16810, 1, 1279200),
   (13629, true, 344619, 5, 30326472),
   (13630, false, 2862864, 17, 4577878584),
   (13631, true, 11412435241, 742, 918497001522675),
   (13634, false, 5184, 1, 907920),
   (13639, true, 351649, 4, 163516785),
   (13677, true, 5540737, 16, 10108135745),
   (13685, true, 25515, 1, 3439800),
   (13695, true, 24249280, 13, 118866939400),
   (13706, true, 2371842, 7, 3503330424),
   (13709, true, 14420193596449, 31510, 18081316193793327543),
   (13715, true, 62465, 2, 7465575),
   (13746, true, 37446, 1, 6740280),
   (13785, false, 257415, 17, 2017033200),
   (13795, true, 19845, 1, 2009700),
   (13799, true, 95667961, 31, 926695367640)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints72

#print axioms CongruentPoints72.on_curve
#print axioms CongruentPoints72.indep
#print axioms CongruentPoints72.count
