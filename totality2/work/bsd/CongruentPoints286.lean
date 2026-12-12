/-
  bsd/CongruentPoints286.lean — T39 goal G359: points for congruent curves in 56001–56200 with Tunnell A = 2B
  (n = 56019, 56033, 56037, 56041, 56069, 56095, 56134, 56155, 56161, 56166, 56173, 56186), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints286
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (56019, true, 14732997, 11, 50210053776),
   (56033, true, 93025, 1, 22648080),
   (56037, false, 1587, 1, 2231460),
   (56041, false, 48841, 1, 6073080),
   (56069, false, 1053, 1, 1819116),
   (56095, true, 23846208880, 211, 3662133068275500),
   (56134, false, 56007, 22, 6429712947),
   (56155, true, 320589025, 38, 5553497431575),
   (56161, false, 204687, 4, 395849097),
   (56166, true, 22859562, 19, 50473912896),
   (56173, true, 68081117209252225, 270642, 17731498612665615436781785),
   (56186, false, 7514, 1, 4826640)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints286

#print axioms CongruentPoints286.on_curve
#print axioms CongruentPoints286.indep
#print axioms CongruentPoints286.count
