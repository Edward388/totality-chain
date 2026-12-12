/-
  bsd/CongruentPoints861.lean — T39 goal G871: points for congruent curves in 171001–171200 with Tunnell A = 2B
  (n = 171017, 171039, 171105, 171113, 171129, 171145, 171151, 171186, 171190, 171195), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints861
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (171017, true, 1566103, 3, 362024740),
   (171039, true, 207036, 1, 53081730),
   (171105, true, 95989905, 7, 936861472800),
   (171113, false, 1183744, 5, 4472531904),
   (171129, true, 1151329, 1, 1221653420),
   (171145, true, 2761329975625, 1617, 4527917081606269000),
   (171151, true, 16394401, 7, 57038424960),
   (171186, false, 1685268, 31, 213551845884),
   (171190, true, 1355075440, 13, 49870785203400),
   (171195, true, 211875, 1, 57460500)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints861

#print axioms CongruentPoints861.on_curve
#print axioms CongruentPoints861.indep
#print axioms CongruentPoints861.count
