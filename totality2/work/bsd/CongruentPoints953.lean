/-
  bsd/CongruentPoints953.lean — T39 goal G880: points for congruent curves in 189401–189600 with Tunnell A = 2B
  (n = 189490, 189501, 189507, 189510, 189511, 189570, 189574, 189587), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints953
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (189490, false, 5684315, 9, 33991992125),
   (189501, true, 1590121, 2, 1762657325),
   (189507, true, 203789953083, 313, 91614533936059980),
   (189510, true, 30673608022380625, 311374, 4301707122319662297789625),
   (189511, false, 148225, 13, 12330401160),
   (189570, true, 239980, 1, 72086300),
   (189574, true, 224422, 1, 56900976),
   (189587, true, 1668787, 1, 2141807640)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints953

#print axioms CongruentPoints953.on_curve
#print axioms CongruentPoints953.indep
#print axioms CongruentPoints953.count
