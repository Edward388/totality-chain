/-
  bsd/CongruentPoints183.lean — T39 goal G247: points for congruent curves in 35401–35600 with Tunnell A = 2B
  (n = 35405, 35409, 35411, 35445, 35457, 35462, 35479, 35483, 35486, 35502, 35510, 35518, 35526, 35535, 35537, 35562, 35581), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints183
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (35405, false, 13924, 37, 5719394274),
   (35409, true, 45177, 1, 5963364),
   (35411, true, 13257449881, 236, 1509490180124355),
   (35445, true, 460275, 1, 311339700),
   (35457, true, 4580717761, 315, 198538466409116),
   (35462, false, 634151, 30, 25410682493),
   (35479, true, 47753, 1, 6984552),
   (35483, true, 694453, 3, 513895220),
   (35486, true, 57238918, 13, 430665619032),
   (35502, true, 53802, 1, 9376920),
   (35510, true, 93999550790, 421, 28754974471123200),
   (35518, true, 936684, 5, 288602748),
   (35526, true, 3392733, 7, 5363910873),
   (35535, true, 2031360, 7, 1491145200),
   (35537, true, 8395140625, 353, 653493529206000),
   (35562, true, 273612, 1, 141906780),
   (35581, false, 236708, 3, 104931854)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints183

#print axioms CongruentPoints183.on_curve
#print axioms CongruentPoints183.indep
#print axioms CongruentPoints183.count
