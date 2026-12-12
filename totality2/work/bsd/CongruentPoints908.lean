/-
  bsd/CongruentPoints908.lean — T39 goal G876: points for congruent curves in 180401–180600 with Tunnell A = 2B
  (n = 180402, 180422, 180429, 180435, 180442, 180445, 180455, 180530, 180551, 180557, 180570, 180583, 180591), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints908
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (180402, false, 157922, 19, 25880257360),
   (180422, false, 162776339, 35, 1907468117841),
   (180429, false, 394971, 7, 5550744060),
   (180435, true, 9172860, 7, 7401688650),
   (180442, true, 34123837725, 179, 6212439468883815),
   (180445, true, 2390000, 1, 3684304500),
   (180455, false, 83655, 1, 46246200),
   (180530, true, 206045, 1, 45081225),
   (180551, true, 16299373561, 17, 2080914060116760),
   (180557, true, 1826812, 3, 1128056410),
   (180570, true, 167207820, 17, 2054148068700),
   (180583, true, 3503337721, 15, 207345109960144),
   (180591, true, 1675639636225, 2167, 1870761398738421880)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints908

#print axioms CongruentPoints908.on_curve
#print axioms CongruentPoints908.indep
#print axioms CongruentPoints908.count
