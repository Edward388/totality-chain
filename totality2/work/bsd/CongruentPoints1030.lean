/-
  bsd/CongruentPoints1030.lean — T39 goal G888: points for congruent curves in 204801–205000 with Tunnell A = 2B
  (n = 204819, 204847, 204890, 204891, 204911, 204938, 204951, 204953, 204981), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1030
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (204819, true, 54200637513, 304, 11823965247656133),
   (204847, true, 28407417025, 228, 4438801821315745),
   (204890, false, 16178750, 13, 123139401000),
   (204891, true, 848475, 1, 758423520),
   (204911, false, 734614111, 80, 29444618377713),
   (204938, true, 18595350, 7, 67489683360),
   (204951, true, 512935786524, 293, 367146037086560550),
   (204953, true, 18068225, 1, 76797183540),
   (204981, true, 207088, 1, 13408948)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints1030

#print axioms CongruentPoints1030.on_curve
#print axioms CongruentPoints1030.indep
#print axioms CongruentPoints1030.count
