/-
  bsd/CongruentPoints721.lean — T39 goal G843: points for congruent curves in 143001–143200 with Tunnell A = 2B
  (n = 143021, 143041, 143045, 143065, 143066, 143070, 143089, 143122, 143153, 143179, 143193), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints721
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (143021, true, 2948089, 4, 3191379315),
   (143041, true, 65369737, 13, 491057464344),
   (143045, true, 2325625, 4, 629314125),
   (143065, false, 260, 1, 2306850),
   (143066, true, 22746284, 7, 103203433740),
   (143070, true, 2033100, 1, 2891745900),
   (143089, true, 2289713, 4, 55046697),
   (143122, true, 153328, 1, 21538440),
   (143153, false, 136900, 1, 15483390),
   (143179, true, 27701083, 7, 141042368928),
   (143193, true, 115843137, 28, 307563528735)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints721

#print axioms CongruentPoints721.on_curve
#print axioms CongruentPoints721.indep
#print axioms CongruentPoints721.count
