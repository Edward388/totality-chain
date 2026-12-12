/-
  bsd/CongruentPoints914.lean — T39 goal G876: points for congruent curves in 181601–181800 with Tunnell A = 2B
  (n = 181623, 181627, 181633, 181649, 181662, 181671, 181681, 181718, 181727, 181769, 181771, 181778, 181797), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints914
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (181623, true, 21645975, 1, 100704862440),
   (181627, true, 724012090321, 1030, 593835676393840881),
   (181633, true, 1129101460431025, 36036, 37103125411606911279895),
   (181649, true, 15808004225, 61, 1985720896716180),
   (181662, true, 817212946, 35, 22478763721744),
   (181671, true, 254673468, 37, 874534901058),
   (181681, false, 152881, 1, 38380560),
   (181718, false, 1489538, 3, 824165000),
   (181727, true, 6708664631881, 3135, 16749054114380630596),
   (181769, true, 236992, 1, 74030376),
   (181771, true, 2148804235966960441, 3104352, 1824305715813465916527828115),
   (181778, true, 343931833, 6, 6377198476915),
   (181797, true, 572296956, 25, 13418360578854)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints914

#print axioms CongruentPoints914.on_curve
#print axioms CongruentPoints914.indep
#print axioms CongruentPoints914.count
