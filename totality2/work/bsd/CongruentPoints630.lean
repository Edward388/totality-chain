/-
  bsd/CongruentPoints630.lean — T39 goal G821: points for congruent curves in 124801–125000 with Tunnell A = 2B
  (n = 124815, 124845, 124854, 124879, 124883, 124894, 124899, 124910, 124915, 124935, 124962, 124982), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints630
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (124815, true, 6531985, 6, 12116832175),
   (124845, true, 178605, 1, 53978400),
   (124854, true, 193548, 1, 65064132),
   (124879, true, 215500198005625, 41229, 545424996946177111400),
   (124883, true, 264275, 1, 119731920),
   (124894, true, 268037, 1, 122783661),
   (124899, true, 580413, 1, 431827272),
   (124910, false, 90, 1, 1185000),
   (124915, true, 241115, 1, 101268300),
   (124935, true, 12177015, 7, 36732148200),
   (124962, false, 191218688, 201, 69762737430080),
   (124982, true, 248768, 1, 107281200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints630

#print axioms CongruentPoints630.on_curve
#print axioms CongruentPoints630.indep
#print axioms CongruentPoints630.count
