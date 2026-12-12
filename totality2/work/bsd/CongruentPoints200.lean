/-
  bsd/CongruentPoints200.lean — T39 goal G265: points for congruent curves in 38801–39000 with Tunnell A = 2B
  (n = 38801, 38815, 38883, 38885, 38890, 38922, 38935, 38953, 38974, 38981, 38982, 38985, 38995), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints200
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (38801, true, 1423249, 1, 1697304960),
   (38815, false, 67081, 13, 1698882528),
   (38883, true, 43936584627, 341, 9160678696419900),
   (38885, false, 729725, 37, 45469937400),
   (38890, false, 285610, 7, 1006902000),
   (38922, false, 15332148, 29, 113242313340),
   (38935, true, 931225, 3, 832582700),
   (38953, true, 1094617225, 161, 13985657585640),
   (38974, false, 13754, 27, 3332091880),
   (38981, true, 89661961, 16, 843734345445),
   (38982, false, 1140624, 125, 650510984376),
   (38985, true, 319225, 2, 157377925),
   (38995, false, 1628176, 113, 635351653068)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints200

#print axioms CongruentPoints200.on_curve
#print axioms CongruentPoints200.indep
#print axioms CongruentPoints200.count
