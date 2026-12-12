/-
  bsd/CongruentPoints675.lean — T39 goal G837: points for congruent curves in 133801–134000 with Tunnell A = 2B
  (n = 133815, 133835, 133841, 133858, 133883, 133889, 133921, 133926, 133954, 133959, 133986), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints675
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (133815, false, 3355935, 199, 9707728783500),
   (133835, true, 707281, 2, 388736271),
   (133841, false, 419033, 3, 731049776),
   (133858, false, 4536567, 26, 192490018245),
   (133883, false, 9332687, 144, 8481083047255),
   (133889, true, 2664823, 3, 3879982288),
   (133921, true, 7005794625390625, 128352, 556553371545642251639375),
   (133926, false, 288466100, 51, 3316468124060),
   (133954, false, 132496, 1, 7174440),
   (133959, false, 476847, 2, 168776433),
   (133986, true, 2472850, 3, 3394936720)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints675

#print axioms CongruentPoints675.on_curve
#print axioms CongruentPoints675.indep
#print axioms CongruentPoints675.count
