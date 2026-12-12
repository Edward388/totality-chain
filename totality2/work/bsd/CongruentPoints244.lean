/-
  bsd/CongruentPoints244.lean — T39 goal G314: points for congruent curves in 47601–47800 with Tunnell A = 2B
  (n = 47614, 47645, 47669, 47670, 47671, 47686, 47697, 47710, 47730, 47742, 47787), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints244
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (47614, true, 93100, 1, 24410820),
   (47645, true, 1909108707025, 3634, 2490446593713747825),
   (47669, true, 36606786241, 658, 5784626225924295),
   (47670, true, 6492654, 1, 16543282392),
   (47671, true, 11556465001, 145, 1237650345839376),
   (47686, true, 89042, 1, 22438584),
   (47697, true, 139307721657, 737, 51088077035894340),
   (47710, true, 1346890, 3, 1481579000),
   (47730, true, 55470, 1, 6656400),
   (47742, true, 11127085225, 366, 960503418427915),
   (47787, true, 796875, 1, 710073000)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints244

#print axioms CongruentPoints244.on_curve
#print axioms CongruentPoints244.indep
#print axioms CongruentPoints244.count
