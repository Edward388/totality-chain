/-
  bsd/CongruentPoints48.lean — T39 goal G102: points for congruent curves in 8801–9000 with Tunnell A = 2B
  (n = 8801, 8806, 8809, 8814, 8815, 8822, 8835, 8845, 8846, 8854, 8855, 8859, 8866, 8878, 8890, 8897, 8906, 8911, 8931, 8942, 8949, 8962, 8965, 8970, 8979, 8983, 8990), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints48
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (8801, true, 458329, 2, 309372075),
   (8806, true, 2280754, 15, 1706003992),
   (8809, true, 15053063, 41, 10497027408),
   (8814, false, 62384426, 179, 2175473408680),
   (8815, true, 3145889, 16, 3887603313),
   (8822, false, 1514051, 25, 6523694793),
   (8835, true, 20815260, 43, 58855147650),
   (8845, true, 18605, 1, 2232600),
   (8846, false, 10098244183, 1118, 452527697772171),
   (8854, true, 9196, 1, 238260),
   (8855, true, 3115420, 13, 4822945050),
   (8859, true, 13467, 1, 1177056),
   (8866, true, 21142, 1, 2790744),
   (8878, true, 436178, 7, 20958960),
   (8890, true, 7903210, 13, 21812859600),
   (8897, true, 2553439, 15, 2533011488),
   (8906, true, 168437353, 54, 2159898125077),
   (8911, true, 26426743, 31, 128521452612),
   (8931, false, 7056, 1, 459900),
   (8942, true, 30258, 1, 5028240),
   (8949, true, 29662828441, 646, 5068148009103755),
   (8962, true, 145188257249281, 40280, 1740637100960395463679),
   (8965, false, 8421875, 93, 223688465000),
   (8970, true, 2682030, 17, 1126452600),
   (8979, true, 835777, 8, 554807519),
   (8983, true, 3333099289, 605, 31547264653788),
   (8990, true, 250821, 5, 55765869)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 27 := rfl

end CongruentPoints48

#print axioms CongruentPoints48.on_curve
#print axioms CongruentPoints48.indep
#print axioms CongruentPoints48.count
