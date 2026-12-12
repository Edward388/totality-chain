/-
  bsd/CongruentPoints142.lean — T39 goal G202: points for congruent curves in 27201–27400 with Tunnell A = 2B
  (n = 27202, 27230, 27231, 27237, 27249, 27255, 27258, 27265, 27269, 27285, 27294, 27295, 27313, 27314, 27334, 27354, 27359, 27370, 27393, 27398, 27399), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints142
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (27202, false, 567, 2, 2590875),
   (27230, true, 5029495366, 269, 328174541229864),
   (27231, true, 34093212, 13, 197246278026),
   (27237, true, 35326389, 25, 183979833912),
   (27249, true, 496552762225, 2629, 323758453752728020),
   (27255, false, 212056320, 107, 3333513178800),
   (27258, true, 54208, 1, 10909360),
   (27265, true, 42025, 1, 6555900),
   (27269, true, 279203389609, 1758, 140648908789877005),
   (27285, true, 1221025, 6, 801462025),
   (27294, false, 20667, 1, 2562957),
   (27295, true, 57516030625, 1391, 5463198237537000),
   (27313, true, 187804188, 1, 2573699893050),
   (27314, true, 599886, 1, 464143680),
   (27334, true, 1195902, 1, 1307464536),
   (27354, true, 37446, 1, 4948560),
   (27359, true, 3433609, 1, 6362275500),
   (27370, true, 129430, 1, 45511200),
   (27393, true, 67068, 1, 15854130),
   (27398, true, 29151472, 31, 67558536360),
   (27399, true, 2382321249529, 8798, 1674940362978284155)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 21 := rfl

end CongruentPoints142

#print axioms CongruentPoints142.on_curve
#print axioms CongruentPoints142.indep
#print axioms CongruentPoints142.count
