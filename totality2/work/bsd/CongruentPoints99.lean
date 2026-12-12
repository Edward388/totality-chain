/-
  bsd/CongruentPoints99.lean — T39 goal G157: points for congruent curves in 18601–18800 with Tunnell A = 2B
  (n = 18615, 18618, 18629, 18654, 18655, 18662, 18678, 18685, 18705, 18715, 18722, 18733, 18735, 18746, 18751, 18753, 18761), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints99
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (18615, true, 13620057025, 826, 574130866620025),
   (18618, true, 1717350, 1, 2250415440),
   (18629, true, 2176875649, 138, 100208606835545),
   (18654, false, 98283, 13, 987840261),
   (18655, true, 6210790495, 109, 489151741287300),
   (18662, false, 2386395252, 839, 631053848047260),
   (18678, false, 12013350, 203, 2667482676720),
   (18685, true, 426725, 1, 278487300),
   (18705, true, 158025, 2, 55331325),
   (18715, true, 737371, 3, 616442156),
   (18722, false, 376475, 59, 39986840355),
   (18733, true, 396275, 1, 249177720),
   (18735, true, 1560001, 8, 1246440799),
   (18746, true, 36386077, 9, 219292796359),
   (18751, true, 23152113, 16, 108979455927),
   (18753, true, 125913, 2, 35885205),
   (18761, false, 1199025, 29, 17226951720)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints99

#print axioms CongruentPoints99.on_curve
#print axioms CongruentPoints99.indep
#print axioms CongruentPoints99.count
