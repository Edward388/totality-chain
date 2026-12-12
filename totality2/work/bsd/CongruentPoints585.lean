/-
  bsd/CongruentPoints585.lean — T39 goal G786: points for congruent curves in 115801–116000 with Tunnell A = 2B
  (n = 115801, 115810, 115842, 115843, 115855, 115863, 115878, 115906, 115913, 115945, 115961, 115962, 115994, 115995), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints585
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (115801, true, 34690671, 5, 203611111656),
   (115810, true, 18124265, 8, 70412769525),
   (115842, false, 51600, 7, 1289344680),
   (115843, true, 100899253, 23, 805176038940),
   (115855, true, 5070505, 4, 10627317525),
   (115863, false, 111012, 1, 11053350),
   (115878, true, 142578, 1, 31367160),
   (115906, false, 45968, 1, 22812504),
   (115913, true, 12283181439169, 7870, 34930522538647058553),
   (115945, true, 1870344958825225, 11592, 80884909121573301976475),
   (115961, true, 3613801, 3, 6577117820),
   (115962, true, 26236672, 9, 125481356000),
   (115994, true, 5001553150, 183, 222812676702440),
   (115995, true, 6952275, 7, 10556439300)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints585

#print axioms CongruentPoints585.on_curve
#print axioms CongruentPoints585.indep
#print axioms CongruentPoints585.count
