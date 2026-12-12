/-
  bsd/CongruentPoints119.lean — T39 goal G178: points for congruent curves in 22601–22800 with Tunnell A = 2B
  (n = 22605, 22614, 22629, 22630, 22633, 22649, 22654, 22661, 22678, 22685, 22695, 22701, 22705, 22715, 22758, 22759, 22774, 22781, 22789, 22790), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints119
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (22605, true, 200475, 1, 89189100),
   (22614, false, 6627, 1, 1760103),
   (22629, true, 157609, 2, 51222925),
   (22630, false, 361252034, 135, 3782124610264),
   (22633, true, 38703873289, 1290, 1753518025743587),
   (22649, true, 2100464, 5, 2931502812),
   (22654, true, 27072, 1, 2438736),
   (22661, true, 11942347, 21, 22594920524),
   (22678, false, 6083586, 35, 66857373288),
   (22685, true, 41729674920480625, 1338238, 1947438698594943983846625),
   (22695, true, 3975680809, 9, 250678575252352),
   (22701, true, 971349, 1, 957071340),
   (22705, true, 5426495, 7, 12372408600),
   (22715, false, 996611, 1257, 35829944423812),
   (22758, true, 30258, 1, 3468600),
   (22759, true, 674686460449, 1330, 553195276940199543),
   (22774, false, 501264, 17, 4646299560),
   (22781, true, 4761229, 3, 10379479220),
   (22789, true, 324586575625, 3186, 129725530210200925),
   (22790, false, 3124810, 133, 712600902000)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 20 := rfl

end CongruentPoints119

#print axioms CongruentPoints119.on_curve
#print axioms CongruentPoints119.indep
#print axioms CongruentPoints119.count
