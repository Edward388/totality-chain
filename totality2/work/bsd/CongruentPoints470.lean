/-
  bsd/CongruentPoints470.lean — T39 goal G712: points for congruent curves in 92801–93000 with Tunnell A = 2B
  (n = 92837, 92851, 92858, 92865, 92874, 92905, 92939, 92971, 92981, 92989), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints470
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (92837, true, 83919187, 7, 767631690540),
   (92851, false, 30899, 1, 15391200),
   (92858, true, 185475787561, 950, 71259908590608309),
   (92865, true, 8413569, 5, 23457030372),
   (92874, true, 452929, 2, 174377665),
   (92905, true, 114262094305, 16, 38623645339155375),
   (92939, true, 665973, 1, 538163472),
   (92971, true, 33358087771, 357, 5695272547534900),
   (92981, true, 128797, 1, 31985316),
   (92989, true, 181737361, 18, 2416100072815)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints470

#print axioms CongruentPoints470.on_curve
#print axioms CongruentPoints470.indep
#print axioms CongruentPoints470.count
