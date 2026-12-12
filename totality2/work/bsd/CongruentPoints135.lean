/-
  bsd/CongruentPoints135.lean — T39 goal G195: points for congruent curves in 25801–26000 with Tunnell A = 2B
  (n = 25806, 25871, 25878, 25909, 25926, 25935, 25942, 25951, 25959, 25979, 25985, 25987, 25991, 25993), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints135
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (25806, true, 53958, 1, 11007432),
   (25871, true, 2217121, 7, 2708431440),
   (25878, false, 761378, 43, 41745800440),
   (25909, true, 12599184518089, 3570, 44705859227489282563),
   (25926, true, 893313884159449, 62240, 26530407952866956795293),
   (25935, true, 1900665, 8, 1276613325),
   (25942, false, 37026, 5, 124591368),
   (25951, true, 8562254117937601, 129007, 791277754564946111255520),
   (25959, true, 259081, 3, 56997820),
   (25979, true, 2932114201, 312, 80351708410115),
   (25985, true, 759829225, 129, 17222203486700),
   (25987, true, 2527161987025, 9846, 317122809548010895),
   (25991, true, 43687, 1, 7339416),
   (25993, false, 2070617, 9, 548683840)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints135

#print axioms CongruentPoints135.on_curve
#print axioms CongruentPoints135.indep
#print axioms CongruentPoints135.count
