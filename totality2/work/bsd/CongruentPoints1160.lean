/-
  bsd/CongruentPoints1160.lean — T39 goal G901: points for congruent curves in 230801–231000 with Tunnell A = 2B
  (n = 230802, 230815, 230846, 230867, 230874, 230885, 230905, 230906, 230945, 230953, 230961, 230979, 230991), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1160
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (230802, false, 135252, 1, 68779620),
   (230815, false, 219961, 1, 32805612),
   (230846, false, 9209263, 8, 35058700761),
   (230867, true, 2217397, 3, 1153046440),
   (230874, false, 5082, 1, 16454592),
   (230885, false, 59536, 1, 54430788),
   (230905, true, 164520175701536004025, 10382208, 2085936875406078133174284158675),
   (230906, false, 172055572, 1169, 4139029737583572),
   (230945, true, 65105920, 13, 420467256000),
   (230953, true, 884328957553561, 8620, 26292929831221524346941),
   (230961, true, 88750647, 1, 836095375044),
   (230979, true, 1266993, 2, 975876993),
   (230991, true, 4045556981449, 4158, 1299980346801348925)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints1160

#print axioms CongruentPoints1160.on_curve
#print axioms CongruentPoints1160.indep
#print axioms CongruentPoints1160.count
