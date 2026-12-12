/-
  bsd/CongruentPoints874.lean — T39 goal G872: points for congruent curves in 173601–173800 with Tunnell A = 2B
  (n = 173614, 173639, 173645, 173649, 173670, 173681, 173706, 173721, 173734, 173755, 173765, 173794, 173795), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints874
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (173614, false, 94178, 3, 478642976),
   (173639, true, 1907161, 1, 2622850440),
   (173645, false, 5628605, 7, 15138348000),
   (173649, false, 176967, 2, 282556197),
   (173670, true, 40222350, 13, 174425466600),
   (173681, true, 14977960398769, 9282, 2539718831358841985),
   (173706, true, 100391850, 23, 405101193120),
   (173721, false, 701080839, 146, 96275474360955),
   (173734, true, 11268125, 7, 24781311225),
   (173755, true, 18019228645, 27, 2418764375505500),
   (173765, false, 870435, 7, 7902149100),
   (173794, false, 226, 23, 1382116560),
   (173795, true, 411845, 1, 239616300)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints874

#print axioms CongruentPoints874.on_curve
#print axioms CongruentPoints874.indep
#print axioms CongruentPoints874.count
