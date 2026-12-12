/-
  bsd/CongruentPoints514.lean — T39 goal G767: points for congruent curves in 101601–101800 with Tunnell A = 2B
  (n = 101606, 101645, 101661, 101667, 101670, 101762, 101795), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints514
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (101606, false, 388244, 7, 3092739180),
   (101645, true, 6200523307225, 4896, 14197828552549738525),
   (101661, true, 222789, 1, 93571380),
   (101667, true, 2521974039749960041, 4980500, 32968370127487811286190411),
   (101670, false, 69696, 1, 19541808),
   (101762, false, 14400, 1, 12088560),
   (101795, true, 25615184651028025, 264202, 3938756316435085160156325)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints514

#print axioms CongruentPoints514.on_curve
#print axioms CongruentPoints514.indep
#print axioms CongruentPoints514.count
