/-
  bsd/CongruentPoints864.lean — T39 goal G871: points for congruent curves in 171601–171800 with Tunnell A = 2B
  (n = 171602, 171615, 171654, 171710, 171715, 171773, 171790), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints864
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (171602, false, 2823299591, 330, 981555474968173),
   (171615, true, 79121551215, 667, 5839331286354300),
   (171654, true, 484218, 1, 315064512),
   (171710, true, 1945790, 1, 2703624000),
   (171715, true, 73220821435, 473, 16866841189854300),
   (171773, false, 441007, 4, 1801496025),
   (171790, false, 13432010, 51, 1636863327800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints864

#print axioms CongruentPoints864.on_curve
#print axioms CongruentPoints864.indep
#print axioms CongruentPoints864.count
