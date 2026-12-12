/-
  bsd/CongruentPoints252.lean — T39 goal G323: points for congruent curves in 49201–49400 with Tunnell A = 2B
  (n = 49215, 49218, 49235, 49241, 49249, 49259, 49267, 49270, 49278, 49282, 49309, 49317, 49322, 49335, 49345, 49351, 49357, 49387, 49390), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints252
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (49215, true, 14182191105625, 9842, 50301292745634792875),
   (49218, true, 5176093, 1, 11775611575),
   (49235, true, 45099260, 23, 247256692950),
   (49241, true, 15301821554921826961, 134811, 59856965872198062647185251080),
   (49249, true, 16265089, 17, 31749711840),
   (49259, false, 25727551, 100, 2495121240543),
   (49267, true, 9137628765993025, 159396, 865240261668246225754655),
   (49270, true, 52650, 1, 4258800),
   (49278, false, 24891311, 120, 3538116242137),
   (49282, false, 48400, 1, 2042040),
   (49309, false, 48373, 1, 2103036),
   (49317, false, 70411875, 41, 367193313900),
   (49322, true, 93563834, 5, 904949402448),
   (49335, true, 117975, 1, 36808200),
   (49345, true, 177500, 1, 71834250),
   (49351, true, 147033, 1, 53108952),
   (49357, true, 5151905787961, 9620, 5408618329365030291),
   (49387, true, 535717, 3, 218878660),
   (49390, true, 436590, 1, 286624800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 19 := rfl

end CongruentPoints252

#print axioms CongruentPoints252.on_curve
#print axioms CongruentPoints252.indep
#print axioms CongruentPoints252.count
