/-
  bsd/CongruentPoints133.lean — T39 goal G193: points for congruent curves in 25401–25600 with Tunnell A = 2B
  (n = 25409, 25413, 25415, 25417, 25438, 25442, 25454, 25467, 25473, 25474, 25485, 25493, 25530, 25555, 25591, 25599), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints133
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (25409, true, 452880961, 127, 4101621625920),
   (25413, true, 1668787, 7, 1435156820),
   (25415, true, 3147973708009, 8899, 4294608171420008052),
   (25417, true, 131383, 1, 46722480),
   (25438, true, 42793984, 15, 277430723648),
   (25442, true, 1281806644561, 6930, 438650926059797191),
   (25454, false, 3752518, 13, 4074198744),
   (25467, false, 216333, 7, 571622220),
   (25473, false, 298116, 5, 307254402),
   (25474, false, 528750, 11, 2208116400),
   (25485, false, 5274735, 38, 83645867025),
   (25493, true, 5877117, 13, 9690712920),
   (25530, false, 1491870, 13, 4944846600),
   (25555, true, 361805, 1, 217083000),
   (25591, true, 35996198236, 1023, 4563174465187750),
   (25599, true, 7096221993, 244, 583829682913323)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints133

#print axioms CongruentPoints133.on_curve
#print axioms CongruentPoints133.indep
#print axioms CongruentPoints133.count
