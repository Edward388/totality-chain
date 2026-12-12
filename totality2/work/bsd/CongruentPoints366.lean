/-
  bsd/CongruentPoints366.lean — T39 goal G527: points for congruent curves in 72001–72200 with Tunnell A = 2B
  (n = 72001, 72013, 72029, 72039, 72041, 72049, 72085, 72087, 72093, 72119, 72142, 72151, 72165, 72174, 72185, 72186), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints366
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (72001, false, 8388161, 17, 55152021960),
   (72013, true, 88412, 1, 15251070),
   (72029, false, 833872151, 188, 69458980998645),
   (72039, true, 114873, 1, 30326472),
   (72041, false, 1800964, 5, 19892466),
   (72049, true, 457442559025, 378, 309310630216798015),
   (72085, true, 327665, 2, 89092575),
   (72087, false, 549081, 5, 1271920572),
   (72093, false, 35643, 1, 11830860),
   (72119, true, 44844415225, 692, 6057893195681805),
   (72142, true, 94192, 1, 18586680),
   (72151, true, 52303472, 11, 372958057836),
   (72165, true, 42675566565, 203, 8794515273750900),
   (72174, true, 1464042, 1, 1769301864),
   (72185, false, 55225, 13, 2866797900),
   (72186, true, 80613, 1, 10188243)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints366

#print axioms CongruentPoints366.on_curve
#print axioms CongruentPoints366.indep
#print axioms CongruentPoints366.count
