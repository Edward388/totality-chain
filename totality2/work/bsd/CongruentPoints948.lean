/-
  bsd/CongruentPoints948.lean — T39 goal G880: points for congruent curves in 188401–188600 with Tunnell A = 2B
  (n = 188430, 188439, 188445, 188474, 188485, 188489, 188494, 188529, 188543, 188571), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints948
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (188430, true, 21869100, 7, 92707767900),
   (188439, true, 347967, 1, 172557684),
   (188445, false, 2919495, 4, 1287169875),
   (188474, true, 9554182, 7, 7566912144),
   (188485, false, 52749725, 139, 26446665957600),
   (188489, true, 56330750281, 527, 4937321079601560),
   (188494, false, 12482, 3, 189526688),
   (188529, true, 14681337, 2, 56179093509),
   (188543, true, 5321437632, 1, 388189214311080),
   (188571, true, 271803, 1, 102053448)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints948

#print axioms CongruentPoints948.on_curve
#print axioms CongruentPoints948.indep
#print axioms CongruentPoints948.count
