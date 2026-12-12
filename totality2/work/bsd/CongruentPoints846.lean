/-
  bsd/CongruentPoints846.lean — T39 goal G870: points for congruent curves in 168001–168200 with Tunnell A = 2B
  (n = 168010, 168059, 168062, 168113, 168135, 168170, 168181, 168191, 168199), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints846
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (168010, true, 11159644225, 132, 1137612009910175),
   (168059, true, 705406813225, 8, 592460601256608555),
   (168062, true, 1163650, 1, 1242098880),
   (168113, true, 599881148273, 773, 458059444751259780),
   (168135, true, 168540, 1, 4793850),
   (168170, true, 365063436, 17, 6913044037116),
   (168181, false, 56644, 1, 37688490),
   (168191, true, 33977252658001, 3017, 197852297514007028880),
   (168199, true, 1338649, 1, 1536542280)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints846

#print axioms CongruentPoints846.on_curve
#print axioms CongruentPoints846.indep
#print axioms CongruentPoints846.count
