/-
  bsd/CongruentPoints1012.lean — T39 goal G886: points for congruent curves in 201201–201400 with Tunnell A = 2B
  (n = 201201, 201205, 201255, 201299, 201305, 201314, 201331, 201351, 201381, 201385), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1012
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (201201, false, 254192631, 38, 2243225736675),
   (201205, false, 193600, 1, 24109800),
   (201255, false, 53361, 1, 44826012),
   (201299, false, 33124, 1, 36137010),
   (201305, true, 231361, 1, 54851316),
   (201314, true, 826587262, 47, 20032388934096),
   (201331, true, 858637, 1, 773454864),
   (201351, true, 100130062263001, 16049, 857082152385959327200),
   (201381, false, 191748, 1, 26947206),
   (201385, true, 4747899025, 129, 231747126741100)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1012

#print axioms CongruentPoints1012.on_curve
#print axioms CongruentPoints1012.indep
#print axioms CongruentPoints1012.count
