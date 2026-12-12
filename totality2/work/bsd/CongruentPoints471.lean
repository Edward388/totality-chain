/-
  bsd/CongruentPoints471.lean — T39 goal G713: points for congruent curves in 93001–93200 with Tunnell A = 2B
  (n = 93010, 93023, 93035, 93041, 93062, 93126, 93130, 93135, 93154, 93171, 93193), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints471
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (93010, false, 36748890, 47, 1225425763800),
   (93023, true, 90345025, 17, 819829974480),
   (93035, true, 3592951893090169, 175744, 129290434913494005496653),
   (93041, false, 38025, 1, 16558620),
   (93062, true, 426512942, 29, 8658856515720),
   (93126, false, 1922, 1, 4081832),
   (93130, true, 2589014, 1, 4163134512),
   (93135, true, 11801535, 11, 12037565700),
   (93154, false, 1286766, 35, 129437397648),
   (93171, false, 492804, 5, 1598135994),
   (93193, false, 389376, 5, 1433363568)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints471

#print axioms CongruentPoints471.on_curve
#print axioms CongruentPoints471.indep
#print axioms CongruentPoints471.count
