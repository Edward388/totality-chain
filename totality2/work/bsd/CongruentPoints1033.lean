/-
  bsd/CongruentPoints1033.lean — T39 goal G888: points for congruent curves in 205401–205600 with Tunnell A = 2B
  (n = 205435, 205447, 205471, 205485, 205486, 205530, 205535, 205537, 205561, 205562, 205570, 205590), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1033
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (205435, true, 8323254640, 199, 160405330047300),
   (205447, false, 78792164, 45, 3626055296666),
   (205471, true, 63679382387803081, 430392, 12883167912212099101039355),
   (205485, true, 80426829, 17, 486421461792),
   (205486, true, 7496334766, 63, 645190301874880),
   (205530, true, 1221025, 2, 997577425),
   (205535, true, 17047895040, 251, 1447808172703200),
   (205537, true, 21125169025, 47, 3069728454703680),
   (205561, true, 310487762401, 671, 165143105181106620),
   (205562, false, 164738, 1, 49903560),
   (205570, true, 64918230124225, 592, 523057867881691349025),
   (205590, true, 384247710, 43, 1098948450600)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints1033

#print axioms CongruentPoints1033.on_curve
#print axioms CongruentPoints1033.indep
#print axioms CongruentPoints1033.count
