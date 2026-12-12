/-
  bsd/CongruentPoints1161.lean — T39 goal G901: points for congruent curves in 231001–231200 with Tunnell A = 2B
  (n = 231041, 231054, 231061, 231130, 231134, 231153, 231166, 231171), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1161
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (231041, true, 8583548323848481, 35120, 794805405184519697507121),
   (231054, false, 1082811, 5, 5904213363),
   (231061, false, 152100, 1, 67836210),
   (231130, true, 165897363025, 708, 48363170405348825),
   (231134, true, 327748012, 7, 5929944781116),
   (231153, true, 2153775, 1, 3142568520),
   (231166, true, 19065177, 2, 83147629629),
   (231171, true, 192608671977, 896, 22614805860597621)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1161

#print axioms CongruentPoints1161.on_curve
#print axioms CongruentPoints1161.indep
#print axioms CongruentPoints1161.count
