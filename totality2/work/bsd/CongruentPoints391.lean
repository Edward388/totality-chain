/-
  bsd/CongruentPoints391.lean — T39 goal G598: points for congruent curves in 77001–77200 with Tunnell A = 2B
  (n = 77010, 77046, 77066, 77073, 77110, 77122, 77129, 77149, 77181, 77190), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints391
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (77010, true, 32853826, 11, 180579333376),
   (77046, true, 99372, 1, 19783764),
   (77066, true, 317417, 2, 42635691),
   (77073, true, 1523459461225, 2438, 1793354542578163565),
   (77110, false, 586190, 3, 284422600),
   (77122, false, 67600, 1, 9651720),
   (77129, true, 347633, 1, 199857372),
   (77149, true, 208399139, 17, 2991190118280),
   (77181, true, 40147736161, 466, 7309851315585065),
   (77190, true, 9721600, 9, 23210840800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints391

#print axioms CongruentPoints391.on_curve
#print axioms CongruentPoints391.indep
#print axioms CongruentPoints391.count
