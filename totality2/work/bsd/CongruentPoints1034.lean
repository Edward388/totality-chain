/-
  bsd/CongruentPoints1034.lean — T39 goal G888: points for congruent curves in 205601–205800 with Tunnell A = 2B
  (n = 205609, 205615, 205621, 205662, 205730, 205766, 205777, 205782), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1034
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (205609, false, 49284, 1, 44314530),
   (205615, false, 13924, 1, 24206874),
   (205621, false, 1808677, 11, 33372039948),
   (205662, true, 273612, 1, 94396140),
   (205730, false, 180735086, 45, 5046218973712),
   (205766, false, 16038, 1, 25979184),
   (205777, true, 11079251923106460058849, 4552685, 1166180094553897407404967078144132),
   (205782, true, 206082, 1, 5046120)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1034

#print axioms CongruentPoints1034.on_curve
#print axioms CongruentPoints1034.indep
#print axioms CongruentPoints1034.count
