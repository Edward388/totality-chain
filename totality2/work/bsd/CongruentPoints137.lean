/-
  bsd/CongruentPoints137.lean — T39 goal G197: points for congruent curves in 26201–26400 with Tunnell A = 2B
  (n = 26209, 26229, 26230, 26238, 26239, 26243, 26245, 26247, 26255, 26265, 26270, 26286, 26310, 26315, 26319, 26327, 26329, 26331, 26358, 26367, 26385, 26386, 26390, 26391), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints137
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (26209, true, 46560446079017809, 679399, 9701700368407414389213360),
   (26229, false, 6627, 1, 2065932),
   (26230, true, 1684071892128025, 120694, 67307698913719822040925),
   (26238, false, 602934, 5, 200600136),
   (26239, true, 1907161, 7, 1945304220),
   (26243, false, 31788127, 44, 223457182095),
   (26245, true, 180625, 2, 62468625),
   (26247, true, 731991, 5, 277558164),
   (26255, true, 2020562746225, 2222, 2866242495346421025),
   (26265, true, 811801, 1, 731049776),
   (26270, false, 37559, 18, 1649521061),
   (26286, true, 26575146, 17, 131281221240),
   (26310, false, 123210, 11, 1116615600),
   (26315, true, 1918225, 8, 1271783175),
   (26319, false, 3562551, 14, 7041713085),
   (26327, false, 19600, 1, 2460780),
   (26329, true, 70344873, 7, 589896235032),
   (26331, true, 1149787, 1, 1232571664),
   (26358, false, 15229981875, 1319, 5337923493110175),
   (26367, true, 811801, 5, 426915424),
   (26385, true, 46411215, 17, 311883364800),
   (26386, true, 30258, 1, 2576112),
   (26390, true, 105625, 2, 1204125),
   (26391, true, 2079417, 7, 2348195256)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 24 := rfl

end CongruentPoints137

#print axioms CongruentPoints137.on_curve
#print axioms CongruentPoints137.indep
#print axioms CongruentPoints137.count
