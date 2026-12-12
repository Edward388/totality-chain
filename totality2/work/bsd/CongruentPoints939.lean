/-
  bsd/CongruentPoints939.lean — T39 goal G879: points for congruent curves in 186601–186800 with Tunnell A = 2B
  (n = 186602, 186613, 186645, 186665, 186666, 186667, 186706, 186711, 186721, 186730, 186789), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints939
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (186602, true, 1762906785025, 2706, 1479016595378754145),
   (186613, false, 95733135475, 1063, 58132447422174180),
   (186645, true, 7214293969, 186, 273267392294897),
   (186665, false, 148225, 1, 43682100),
   (186666, false, 10417998, 11, 64684371096),
   (186667, true, 19952100666129025, 288502, 1768133846454628318717095),
   (186706, true, 104368654, 15, 976055652208),
   (186711, false, 4944996903, 178, 228332416811499),
   (186721, false, 182329, 1, 17191020),
   (186730, true, 345845, 1, 171193275),
   (186789, false, 116964, 1, 49807170)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints939

#print axioms CongruentPoints939.on_curve
#print axioms CongruentPoints939.indep
#print axioms CongruentPoints939.count
