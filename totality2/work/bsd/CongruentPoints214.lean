/-
  bsd/CongruentPoints214.lean — T39 goal G281: points for congruent curves in 41601–41800 with Tunnell A = 2B
  (n = 41615, 41622, 41646, 41658, 41665, 41678, 41685, 41689, 41695, 41710, 41718, 41723, 41761, 41766, 41789, 41790), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints214
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (41615, false, 2019241, 17, 16847393052),
   (41622, false, 150, 1, 509760),
   (41646, true, 263538, 1, 133589808),
   (41658, true, 252333, 1, 125014545),
   (41665, false, 27225, 1, 5204100),
   (41678, true, 824436760225, 516, 748508397078993265),
   (41685, false, 2040755871, 1346, 3410411891191767),
   (41689, true, 944517289, 7, 29027781953640),
   (41695, true, 1452025, 2, 1738110075),
   (41710, true, 20229350, 17, 73068412200),
   (41718, true, 2720840353009, 6850, 3117119754397755223),
   (41723, false, 6875, 1, 3412200),
   (41761, false, 289, 1, 709920),
   (41766, true, 727218, 1, 619126632),
   (41789, false, 39708196, 1205, 382363173963342),
   (41790, true, 59290, 1, 10241000)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints214

#print axioms CongruentPoints214.on_curve
#print axioms CongruentPoints214.indep
#print axioms CongruentPoints214.count
