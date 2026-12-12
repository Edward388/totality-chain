/-
  bsd/CongruentPoints1191.lean — T39 goal G904: points for congruent curves in 237001–237200 with Tunnell A = 2B
  (n = 237055, 237073, 237083, 237090, 237103, 237161, 237185), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1191
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (237055, true, 10272569857225, 2547, 32553438645398348600),
   (237073, false, 180625, 1, 65259600),
   (237083, true, 376475, 1, 179438160),
   (237090, true, 247254, 1, 34888392),
   (237103, true, 29345403025, 223, 4603381549887120),
   (237161, false, 233289, 1, 20614440),
   (237185, false, 226576, 1, 33388068)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints1191

#print axioms CongruentPoints1191.on_curve
#print axioms CongruentPoints1191.indep
#print axioms CongruentPoints1191.count
