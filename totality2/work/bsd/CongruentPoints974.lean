/-
  bsd/CongruentPoints974.lean — T39 goal G882: points for congruent curves in 193601–193800 with Tunnell A = 2B
  (n = 193629, 193641, 193695, 193710, 193769, 193781, 193791), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints974
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (193629, true, 810255837, 53, 17095192198524),
   (193641, false, 5103, 1, 13827996),
   (193695, true, 6664415891809, 4370, 14311220436562425623),
   (193710, false, 19487400339, 607, 9584794447555041),
   (193769, true, 977500225, 71, 1165184895420),
   (193781, true, 2056579, 3, 1563000040),
   (193791, false, 876096, 5, 4459949208)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints974

#print axioms CongruentPoints974.on_curve
#print axioms CongruentPoints974.indep
#print axioms CongruentPoints974.count
