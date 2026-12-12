/-
  bsd/CongruentPoints983.lean — T39 goal G883: points for congruent curves in 195401–195600 with Tunnell A = 2B
  (n = 195409, 195470, 195486, 195495, 195505, 195514, 195526, 195545, 195566), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints983
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (195409, true, 36394992, 1, 219561496644),
   (195470, true, 2379520, 1, 3658168800),
   (195486, true, 697686, 1, 559417320),
   (195495, false, 3249, 1, 11141676),
   (195505, false, 28224, 1, 32500776),
   (195514, true, 406802, 1, 227531304),
   (195526, true, 388709207468, 629, 237499085129231532),
   (195545, false, 73971695, 66, 7298330625775),
   (195566, false, 176400, 1, 35462280)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints983

#print axioms CongruentPoints983.on_curve
#print axioms CongruentPoints983.indep
#print axioms CongruentPoints983.count
