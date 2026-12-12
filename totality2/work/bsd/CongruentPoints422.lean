/-
  bsd/CongruentPoints422.lean — T39 goal G640: points for congruent curves in 83201–83400 with Tunnell A = 2B
  (n = 83213, 83215, 83245, 83265, 83266, 83293, 83321, 83334, 83335, 83345, 83390), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints422
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (83213, true, 43457656225, 178, 9042712492825335),
   (83215, true, 2289169, 1, 3461223528),
   (83245, false, 40000, 1, 14601000),
   (83265, true, 93025, 1, 12651400),
   (83266, false, 34, 1, 485520),
   (83293, false, 8538372, 11, 15646317030),
   (83321, true, 693426889, 71, 14529113724840),
   (83334, false, 18818, 1, 11136376),
   (83335, true, 447642621721, 1426, 277210405379489931),
   (83345, true, 197500, 1, 79572750),
   (83390, true, 2326581, 1, 3546484971)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints422

#print axioms CongruentPoints422.on_curve
#print axioms CongruentPoints422.indep
#print axioms CongruentPoints422.count
