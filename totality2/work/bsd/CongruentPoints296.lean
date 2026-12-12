/-
  bsd/CongruentPoints296.lean — T39 goal G370: points for congruent curves in 58001–58200 with Tunnell A = 2B
  (n = 58030, 58039, 58091, 58110, 58123, 58145), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints296
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (58030, false, 12544, 1, 6345696),
   (58039, true, 8041109419225, 3031, 22751868379695454320),
   (58091, true, 1365388003638649, 7740, 50452502609024491729357),
   (58110, true, 432666, 1, 282017736),
   (58123, true, 77077, 1, 14054040),
   (58145, false, 44100, 1, 7957950)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints296

#print axioms CongruentPoints296.on_curve
#print axioms CongruentPoints296.indep
#print axioms CongruentPoints296.count
