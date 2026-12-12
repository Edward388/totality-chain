/-
  bsd/CongruentPoints1019.lean — T39 goal G887: points for congruent curves in 202601–202800 with Tunnell A = 2B
  (n = 202623, 202633, 202649, 202665, 202705, 202723, 202730, 202735, 202742, 202745, 202746), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1019
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (202623, true, 26126448, 1, 133538807340),
   (202633, false, 75625, 1, 51697800),
   (202649, false, 5476, 1, 14990550),
   (202665, true, 413340, 1, 231607350),
   (202705, false, 119068775, 38, 2917764700725),
   (202723, true, 6405819722413225, 36162, 512259302975552582566285),
   (202730, true, 413996, 1, 232251756),
   (202735, true, 792141025, 56, 13299072726225),
   (202742, true, 3396753, 4, 1857005625),
   (202745, true, 13461489, 8, 13148820663),
   (202746, true, 212268, 1, 28962612)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints1019

#print axioms CongruentPoints1019.on_curve
#print axioms CongruentPoints1019.indep
#print axioms CongruentPoints1019.count
