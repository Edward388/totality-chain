/-
  bsd/CongruentPoints1070.lean — T39 goal G892: points for congruent curves in 212801–213000 with Tunnell A = 2B
  (n = 212815, 212842, 212885, 212894, 212935, 212947, 212969, 212970), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1070
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (212815, true, 130141480060, 737, 21568925804465550),
   (212842, false, 122880512747, 779, 13947075427044075),
   (212885, true, 191477098125625, 10726, 2627805055793025961125),
   (212894, false, 4823365172, 1803, 48063943365405452),
   (212935, true, 156924585, 2, 1965758154675),
   (212947, true, 682724641, 50, 11168360511561),
   (212969, true, 23786584441, 217, 3326597769289080),
   (212970, true, 29020650, 1, 156332404800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1070

#print axioms CongruentPoints1070.on_curve
#print axioms CongruentPoints1070.indep
#print axioms CongruentPoints1070.count
