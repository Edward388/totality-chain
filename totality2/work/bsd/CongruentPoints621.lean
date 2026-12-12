/-
  bsd/CongruentPoints621.lean — T39 goal G820: points for congruent curves in 123001–123200 with Tunnell A = 2B
  (n = 123026, 123046, 123063, 123071, 123087, 123110, 123135, 123162), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints621
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (123026, true, 337842, 1, 182885136),
   (123046, true, 49156877, 19, 147618101631),
   (123063, true, 183388, 1, 58225690),
   (123071, true, 59483795449, 366, 13939355437042555),
   (123087, true, 141517314171025, 28149, 1219861519997035303180),
   (123110, true, 478262775510, 77, 330749627703955200),
   (123135, true, 245392225, 43, 1434070909700),
   (123162, true, 10064496, 5, 30398304456)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints621

#print axioms CongruentPoints621.on_curve
#print axioms CongruentPoints621.indep
#print axioms CongruentPoints621.count
