/-
  bsd/CongruentPoints1143.lean — T39 goal G899: points for congruent curves in 227401–227600 with Tunnell A = 2B
  (n = 227405, 227454, 227513, 227535, 227563, 227571, 227573, 227590, 227591), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1143
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (227405, true, 72188218213225, 3898, 612634454139473316525),
   (227454, true, 316540150, 33, 3506505165640),
   (227513, true, 243823932, 17, 3666231461970),
   (227535, true, 2035182769, 91, 34701661438172),
   (227563, true, 9392859, 5, 22906052148),
   (227571, true, 186741804177, 638, 70069973524033041),
   (227573, true, 218810512140025, 24442, 2536098407648989655355),
   (227590, false, 87131, 1, 62061747),
   (227591, true, 49545862921, 237, 10654954727129740)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints1143

#print axioms CongruentPoints1143.on_curve
#print axioms CongruentPoints1143.indep
#print axioms CongruentPoints1143.count
