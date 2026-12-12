/-
  bsd/CongruentPoints789.lean — T39 goal G855: points for congruent curves in 156601–156800 with Tunnell A = 2B
  (n = 156605, 156615, 156633, 156655, 156678, 156689, 156723, 156769, 156774, 156791), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints789
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (156605, true, 163805, 1, 19439400),
   (156615, true, 2328540, 1, 3545202150),
   (156633, true, 85386567, 1, 789011982360),
   (156655, true, 251006010025, 537, 123701864612486300),
   (156678, true, 1503378, 1, 1833288840),
   (156689, true, 1473715321, 95, 15925952897244),
   (156723, true, 4047141, 5, 2039759064),
   (156769, true, 148850047, 29, 842962047564),
   (156774, true, 401157, 1, 233874531),
   (156791, true, 55789022809, 7, 13177199695469160)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints789

#print axioms CongruentPoints789.on_curve
#print axioms CongruentPoints789.indep
#print axioms CongruentPoints789.count
