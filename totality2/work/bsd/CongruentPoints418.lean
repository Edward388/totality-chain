/-
  bsd/CongruentPoints418.lean — T39 goal G634: points for congruent curves in 82401–82600 with Tunnell A = 2B
  (n = 82402, 82410, 82415, 82438, 82445, 82446, 82470, 82535, 82551, 82555, 82574, 82585), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints418
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (82402, false, 79202, 1, 6399840),
   (82410, true, 1656441, 4, 1290367539),
   (82415, true, 222865, 1, 97753200),
   (82438, true, 28538494, 15, 115863799528),
   (82445, true, 472845025, 58, 8327573598825),
   (82446, true, 131118, 1, 36917712),
   (82470, true, 83205, 1, 3183075),
   (82535, true, 33490830025, 582, 3374768166926275),
   (82551, false, 22743, 2, 49679091),
   (82555, true, 3783025, 2, 7329897825),
   (82574, true, 4300162, 3, 8782996384),
   (82585, true, 840775, 3, 360369100)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints418

#print axioms CongruentPoints418.on_curve
#print axioms CongruentPoints418.indep
#print axioms CongruentPoints418.count
