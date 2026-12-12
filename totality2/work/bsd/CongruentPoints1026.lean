/-
  bsd/CongruentPoints1026.lean — T39 goal G888: points for congruent curves in 204001–204200 with Tunnell A = 2B
  (n = 204001, 204005, 204010, 204015, 204054, 204126, 204135), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1026
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (204001, true, 21804400, 9, 66429801460),
   (204005, true, 80069191225, 622, 3814460781903525),
   (204010, true, 442060, 1, 260744100),
   (204015, true, 53332335, 13, 297145314900),
   (204054, false, 1834764474, 541, 2556964879594560),
   (204126, false, 189003, 1, 33521301),
   (204135, true, 382531785, 22, 7227857944125)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints1026

#print axioms CongruentPoints1026.on_curve
#print axioms CongruentPoints1026.indep
#print axioms CongruentPoints1026.count
