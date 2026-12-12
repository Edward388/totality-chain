/-
  bsd/CongruentPoints256.lean — T39 goal G328: points for congruent curves in 50001–50200 with Tunnell A = 2B
  (n = 50014, 50037, 50055, 50061, 50089, 50091, 50135, 50141, 50149, 50161, 50169, 50190), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints256
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (50014, true, 13196386, 15, 25039496384),
   (50037, true, 229371025, 58, 2359800016145),
   (50055, true, 86066271, 23, 759725500644),
   (50061, true, 29345217, 8, 158016338271),
   (50089, true, 78185666689, 1145, 11865521232915012),
   (50091, true, 1274931, 5, 270181296),
   (50135, true, 410167385, 41, 8129710396200),
   (50141, true, 229957, 1, 107619876),
   (50149, true, 17397741229, 445, 1884199832366808),
   (50161, true, 727758529, 119, 4270884257520),
   (50169, false, 44100, 1, 5022990),
   (50190, true, 61440, 1, 8784000)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints256

#print axioms CongruentPoints256.on_curve
#print axioms CongruentPoints256.indep
#print axioms CongruentPoints256.count
