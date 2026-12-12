/-
  bsd/CongruentPoints836.lean — T39 goal G869: points for congruent curves in 166001–166200 with Tunnell A = 2B
  (n = 166019, 166022, 166049, 166074, 166129, 166135, 166166, 166179, 166189), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints836
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (166019, true, 11504668, 1, 39018081522),
   (166022, true, 1221025, 2, 1132228305),
   (166049, false, 101124, 1, 41882190),
   (166074, false, 3971159, 390, 50337250816139),
   (166129, true, 198927, 1, 48803424),
   (166135, true, 381820760560, 1293, 161890066928267900),
   (166166, true, 198198, 1, 48096048),
   (166179, true, 308265917089, 554, 168795620322621175),
   (166189, true, 16503024218025409, 215670, 1873094145011679130975673)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints836

#print axioms CongruentPoints836.on_curve
#print axioms CongruentPoints836.indep
#print axioms CongruentPoints836.count
