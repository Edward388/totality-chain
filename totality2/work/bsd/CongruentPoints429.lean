/-
  bsd/CongruentPoints429.lean — T39 goal G650: points for congruent curves in 84601–84800 with Tunnell A = 2B
  (n = 84606, 84615, 84621, 84630, 84651, 84667, 84686, 84687, 84693, 84694, 84706, 84714, 84761, 84791), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints429
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (84606, true, 6740278, 1, 17497761688),
   (84615, false, 11695335, 47, 637966087200),
   (84621, true, 45765887972401, 15190, 280017972169781686399),
   (84630, true, 124930, 1, 32481800),
   (84651, false, 302847, 26, 31490847207),
   (84667, true, 119480531, 35, 648364245696),
   (84686, true, 101614, 1, 17901360),
   (84687, true, 6180752973595225, 194081, 416199040940023237409140),
   (84693, true, 1746507, 1, 2305389240),
   (84694, true, 765850, 3, 64944080),
   (84706, true, 27040272850, 173, 4426897168883280),
   (84714, false, 70602, 1, 12439728),
   (84761, true, 3530434671686521, 203320, 25652612545956602063181),
   (84791, true, 769119289, 73, 17260867223160)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints429

#print axioms CongruentPoints429.on_curve
#print axioms CongruentPoints429.indep
#print axioms CongruentPoints429.count
