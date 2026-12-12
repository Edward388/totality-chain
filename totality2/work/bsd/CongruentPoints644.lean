/-
  bsd/CongruentPoints644.lean — T39 goal G831: points for congruent curves in 127601–127800 with Tunnell A = 2B
  (n = 127657, 127659, 127686, 127730, 127735, 127749, 127761, 127762, 127770, 127790), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints644
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (127657, true, 305865435802081, 48805, 578785833137400382104),
   (127659, false, 5355525, 11, 33529573980),
   (127686, false, 246302862, 71, 9332870346072),
   (127730, true, 81135245570, 157, 23093359011268800),
   (127735, true, 173783183809225, 2254, 2290912996842702411075),
   (127749, false, 5804643, 7, 5645117556),
   (127761, true, 266511, 1, 120745800),
   (127762, true, 22619538, 7, 103376198640),
   (127770, false, 126150, 1, 7203600),
   (127790, true, 328201956159025, 5996, 5945237280255309261225)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints644

#print axioms CongruentPoints644.on_curve
#print axioms CongruentPoints644.indep
#print axioms CongruentPoints644.count
