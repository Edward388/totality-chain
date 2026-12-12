/-
  bsd/CongruentPoints1167.lean — T39 goal G902: points for congruent curves in 232201–232400 with Tunnell A = 2B
  (n = 232201, 232215, 232226, 232274, 232322, 232329, 232349, 232386), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1167
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (232201, true, 240916212406918464025, 17969928, 3553649532356784298782808111235),
   (232215, true, 281535, 1, 84460500),
   (232226, true, 3896364114241, 1596, 7601965679417096735),
   (232274, false, 239420303, 36, 2823394314761),
   (232322, false, 230400, 1, 14314560),
   (232329, false, 2863929, 7, 18645907680),
   (232349, true, 172245193029, 739, 48341275597327440),
   (232386, true, 340186, 1, 144904760)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1167

#print axioms CongruentPoints1167.on_curve
#print axioms CongruentPoints1167.indep
#print axioms CongruentPoints1167.count
