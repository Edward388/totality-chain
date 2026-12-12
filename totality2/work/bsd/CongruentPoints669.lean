/-
  bsd/CongruentPoints669.lean — T39 goal G837: points for congruent curves in 132601–132800 with Tunnell A = 2B
  (n = 132605, 132634, 132639, 132641, 132730, 132734, 132735, 132745, 132751), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints669
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (132605, true, 520656049225, 802, 370611957745985475),
   (132634, true, 146412, 1, 23725716),
   (132639, true, 255972028, 3, 4095284155118),
   (132641, true, 1103103, 1, 1150168728),
   (132730, false, 132496, 1, 2867592),
   (132734, true, 314678, 1, 160050072),
   (132735, true, 237930625, 37, 2369177886500),
   (132745, true, 4563286354225, 1382, 9732966973423379775),
   (132751, true, 23126875339681, 9863, 92264022934594799520)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints669

#print axioms CongruentPoints669.on_curve
#print axioms CongruentPoints669.indep
#print axioms CongruentPoints669.count
