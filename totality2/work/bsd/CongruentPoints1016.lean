/-
  bsd/CongruentPoints1016.lean — T39 goal G887: points for congruent curves in 202001–202200 with Tunnell A = 2B
  (n = 202030, 202037, 202055, 202134, 202135, 202139, 202170, 202182), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1016
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (202030, true, 257645, 1, 81158175),
   (202037, true, 556875, 1, 387248400),
   (202055, true, 124395201, 20, 1054674451551),
   (202134, true, 57709257, 16, 194076231291),
   (202135, true, 29551455015625, 5547, 157047185273554227500),
   (202139, true, 387900, 1, 206194710),
   (202170, false, 2669334, 11, 39728526336),
   (202182, false, 2898150, 7, 16127691840)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1016

#print axioms CongruentPoints1016.on_curve
#print axioms CongruentPoints1016.indep
#print axioms CongruentPoints1016.count
