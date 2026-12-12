/-
  bsd/CongruentPoints595.lean — T39 goal G797: points for congruent curves in 117801–118000 with Tunnell A = 2B
  (n = 117817, 117822, 117838, 117869, 117910, 117929, 117995), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints595
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (117817, true, 3802183, 1, 7410387600),
   (117822, true, 12901509, 5, 45116576973),
   (117838, true, 2653293125, 31, 136546928934675),
   (117869, false, 1028078811, 887, 2973263184194220),
   (117910, true, 10020010, 9, 9593183600),
   (117929, true, 148766809, 23, 1647260956200),
   (117995, true, 9842045, 1, 30874277700)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints595

#print axioms CongruentPoints595.on_curve
#print axioms CongruentPoints595.indep
#print axioms CongruentPoints595.count
