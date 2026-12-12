/-
  bsd/CongruentPoints520.lean — T39 goal G772: points for congruent curves in 102801–103000 with Tunnell A = 2B
  (n = 102806, 102810, 102830, 102883, 102889, 102905, 102934, 102935, 102985, 102986, 102999), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints520
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (102806, true, 847469377561, 812, 777664637003179395),
   (102810, true, 3330150, 1, 6074193600),
   (102830, false, 63504, 1, 20381256),
   (102883, true, 39263612, 19, 79802002650),
   (102889, true, 6661561, 7, 11238190200),
   (102905, true, 332880025, 38, 5434704105675),
   (102934, true, 99022508, 1, 985372977108),
   (102935, true, 6293440220929, 6162, 12374466645373574617),
   (102985, true, 404915207475025, 4401, 8147809421663186564900),
   (102986, false, 2944656, 25, 110336840328),
   (102999, false, 13180167, 16, 82909583757)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints520

#print axioms CongruentPoints520.on_curve
#print axioms CongruentPoints520.indep
#print axioms CongruentPoints520.count
