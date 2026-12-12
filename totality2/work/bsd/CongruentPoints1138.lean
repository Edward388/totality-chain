/-
  bsd/CongruentPoints1138.lean — T39 goal G899: points for congruent curves in 226401–226600 with Tunnell A = 2B
  (n = 226446, 226453, 226499, 226505, 226551, 226569, 226570, 226577, 226590, 226595), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1138
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (226446, false, 125497731, 131, 43510952763495),
   (226453, true, 67230622169029225, 542286, 2393342507402217188887085),
   (226499, false, 374592011, 117, 59569557682760),
   (226505, true, 277570325745, 929, 103819611386529900),
   (226551, true, 28735239, 5, 151014267612),
   (226569, false, 476847, 2, 532188657),
   (226570, false, 587275, 7, 8495926725),
   (226577, true, 4032885025, 102, 207800789135095),
   (226590, true, 1122160, 1, 1164241000),
   (226595, true, 248645, 1, 51044700)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1138

#print axioms CongruentPoints1138.on_curve
#print axioms CongruentPoints1138.indep
#print axioms CongruentPoints1138.count
