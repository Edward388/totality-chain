/-
  bsd/CongruentPoints803.lean — T39 goal G856: points for congruent curves in 159401–159600 with Tunnell A = 2B
  (n = 159443, 159451, 159486, 159493, 159530, 159542, 159581, 159590), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints803
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (159443, false, 34744547, 23, 453028080120),
   (159451, true, 8014077, 7, 5048969316),
   (159486, false, 4784694, 11, 40893863400),
   (159493, true, 149729725, 23, 1513579614660),
   (159530, true, 845509, 1, 763494627),
   (159542, true, 22979224921, 360, 1519835305186781),
   (159581, false, 112407813, 73, 8937121247796),
   (159590, true, 193210, 1, 47871600)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints803

#print axioms CongruentPoints803.on_curve
#print axioms CongruentPoints803.indep
#print axioms CongruentPoints803.count
