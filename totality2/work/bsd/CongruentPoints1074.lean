/-
  bsd/CongruentPoints1074.lean — T39 goal G892: points for congruent curves in 213601–213800 with Tunnell A = 2B
  (n = 213619, 213634, 213655, 213661, 213670, 213695, 213707, 213710, 213730, 213743), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1074
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (213619, false, 213444, 1, 3993990),
   (213634, false, 41489150, 33, 1474508611520),
   (213655, false, 175655, 3, 802539100),
   (213661, true, 26926627525, 93, 4408062773251760),
   (213670, true, 863041, 2, 111332289),
   (213695, true, 36449742455, 377, 3847414173462300),
   (213707, true, 181275835225, 356, 76314579090819165),
   (213710, true, 57164940, 13, 335018306700),
   (213730, false, 2035220, 67, 1368736330500),
   (213743, true, 1694435907025, 286, 2205538279153951695)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1074

#print axioms CongruentPoints1074.on_curve
#print axioms CongruentPoints1074.indep
#print axioms CongruentPoints1074.count
