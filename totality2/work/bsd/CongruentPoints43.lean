/-
  bsd/CongruentPoints43.lean — T39 goal G97: points for congruent curves in 7801–8000 with Tunnell A = 2B
  (n = 7805, 7819, 7837, 7847, 7854, 7863, 7870, 7871, 7874, 7878, 7881, 7885, 7886, 7910, 7917, 7926, 7949, 7966, 7982, 7991, 7995), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints43
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (7805, true, 12183605, 11, 42398945400),
   (7819, false, 1695204, 29, 8272276530),
   (7837, true, 12364822813225, 10148, 43386512848116550485),
   (7847, true, 458752, 3, 307014400),
   (7854, true, 12138, 1, 1019592),
   (7863, false, 29241, 5, 33240348),
   (7870, false, 69620, 3, 3439700),
   (7871, false, 268133023, 688, 60849120622191),
   (7874, true, 7753922, 1, 21591455424),
   (7878, true, 795678, 7, 620628840),
   (7881, true, 3845521, 22, 957389615),
   (7885, true, 130891, 3, 39790864),
   (7886, true, 7769682, 1, 21657316464),
   (7910, true, 48734, 1, 10615752),
   (7917, true, 2881788, 19, 626788890),
   (7926, false, 1255827, 13, 522200817),
   (7949, true, 86502456769, 3290, 2625043297484103),
   (7966, false, 1254400, 13, 547404480),
   (7982, true, 1225237, 3, 1353886885),
   (7991, true, 2443359765625, 7566, 3751746155449373125),
   (7995, true, 42025, 2, 5589325)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 21 := rfl

end CongruentPoints43

#print axioms CongruentPoints43.on_curve
#print axioms CongruentPoints43.indep
#print axioms CongruentPoints43.count
