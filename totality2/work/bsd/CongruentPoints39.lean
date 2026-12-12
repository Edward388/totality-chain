/-
  bsd/CongruentPoints39.lean — T39 goal G93: points for congruent curves in 7001–7200 with Tunnell A = 2B
  (n = 7001, 7005, 7014, 7015, 7022, 7031, 7046, 7070, 7077, 7085, 7093, 7095, 7134, 7157, 7170, 7189), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints39
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (7001, true, 518268968281, 1009, 373071209065760520),
   (7005, false, 1805, 43, 550279900),
   (7014, true, 7098, 1, 91728),
   (7015, true, 93025, 3, 20837600),
   (7022, true, 5190642, 17, 10884560400),
   (7031, true, 544231, 7, 310801800),
   (7046, true, 46781917, 69, 223022764601),
   (7070, false, 28224, 5, 29312976),
   (7077, true, 63525, 1, 15911280),
   (7085, true, 12200385339025, 36442, 27127933528433681775),
   (7093, true, 1721881962025, 13566, 1473464813470134605),
   (7095, false, 216275895, 182, 1352396729475),
   (7134, true, 13858, 1, 1398592),
   (7157, false, 8473412, 829, 14317546280070),
   (7170, true, 999045, 1, 998542125),
   (7189, true, 1683964, 15, 607761062)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints39

#print axioms CongruentPoints39.on_curve
#print axioms CongruentPoints39.indep
#print axioms CongruentPoints39.count
