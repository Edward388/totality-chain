/-
  bsd/CongruentPoints246.lean — T39 goal G317: points for congruent curves in 48001–48200 with Tunnell A = 2B
  (n = 48018, 48026, 48053, 48057, 48059, 48093, 48110, 48121, 48127, 48145, 48146, 48174, 48189), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints246
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (48018, false, 8915766, 55, 432901529352),
   (48026, true, 128797, 1, 42889401),
   (48053, true, 162155902062025, 11086, 2063530655917526638845),
   (48057, true, 92843342025625, 37324, 619823163029130894275),
   (48059, true, 1167067, 1, 1259723256),
   (48093, true, 45351699, 5, 305307637668),
   (48110, true, 16803106, 3, 68855734304),
   (48121, true, 27512007645721, 18120, 118136460121633766269),
   (48127, true, 21495509505625, 4472, 99560214440932455075),
   (48145, false, 4900, 1, 3352650),
   (48146, false, 350, 3, 8106560),
   (48174, true, 139238400, 11, 1641563300160),
   (48189, false, 268203, 7, 1214943444)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints246

#print axioms CongruentPoints246.on_curve
#print axioms CongruentPoints246.indep
#print axioms CongruentPoints246.count
