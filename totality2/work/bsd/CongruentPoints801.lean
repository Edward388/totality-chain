/-
  bsd/CongruentPoints801.lean — T39 goal G856: points for congruent curves in 159001–159200 with Tunnell A = 2B
  (n = 159006, 159063, 159086, 159114, 159131, 159137, 159159, 159166, 159177, 159181, 159185), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints801
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (159006, false, 126150, 1, 34378920),
   (159063, true, 4695477279025, 5306, 3059264297186830655),
   (159086, true, 208658, 1, 61674912),
   (159114, true, 7976454, 5, 19526359392),
   (159131, false, 2428447, 4, 1192161327),
   (159137, true, 276860346257, 958, 123758586684702255),
   (159159, true, 194775, 1, 49550760),
   (159166, false, 3625216, 5, 3123630048),
   (159177, true, 1863217225, 36, 79931294600635),
   (159181, false, 4517359, 10, 32441508561),
   (159185, true, 12830311, 7, 36489404484)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints801

#print axioms CongruentPoints801.on_curve
#print axioms CongruentPoints801.indep
#print axioms CongruentPoints801.count
