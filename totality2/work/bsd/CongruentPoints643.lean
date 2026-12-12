/-
  bsd/CongruentPoints643.lean — T39 goal G831: points for congruent curves in 127401–127600 with Tunnell A = 2B
  (n = 127446, 127455, 127490, 127551, 127571, 127586), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints643
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (127446, false, 87081366603, 1781, 116492829479844741),
   (127455, true, 100277642895, 871, 8414924457166200),
   (127490, true, 229900, 1, 91730100),
   (127551, false, 127449, 1, 1820700),
   (127571, true, 525625, 2, 91395675),
   (127586, false, 578, 1, 3067344)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints643

#print axioms CongruentPoints643.on_curve
#print axioms CongruentPoints643.indep
#print axioms CongruentPoints643.count
