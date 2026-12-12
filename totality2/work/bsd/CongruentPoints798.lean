/-
  bsd/CongruentPoints798.lean — T39 goal G856: points for congruent curves in 158401–158600 with Tunnell A = 2B
  (n = 158413, 158430, 158431, 158543, 158574, 158585), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints798
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (158413, true, 12956130625, 66, 1472638429538425),
   (158430, false, 5018430, 31, 340885630800),
   (158431, false, 148225, 1, 21538440),
   (158543, false, 703423, 8, 8489638815),
   (158574, true, 229957, 1, 79860781),
   (158585, true, 6248249, 5, 12071617068)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints798

#print axioms CongruentPoints798.on_curve
#print axioms CongruentPoints798.indep
#print axioms CongruentPoints798.count
