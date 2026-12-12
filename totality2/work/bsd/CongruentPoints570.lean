/-
  bsd/CongruentPoints570.lean — T39 goal G784: points for congruent curves in 112801–113000 with Tunnell A = 2B
  (n = 112834, 112839, 112846, 112889, 112895, 112910, 112913, 112926, 112931, 112938, 112955, 112963, 112970, 112983), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints570
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (112834, false, 12482, 1, 12528768),
   (112839, false, 1432809, 5, 2908724364),
   (112846, true, 118354, 1, 12276720),
   (112889, true, 112903, 1, 597408),
   (112895, true, 14151719521, 305, 1128424920202944),
   (112910, false, 112896, 1, 597408),
   (112913, true, 100987566252049, 14145, 989129811748550198032),
   (112926, true, 168432, 1, 51287544),
   (112931, true, 1221025, 2, 1253504265),
   (112938, true, 122955882, 17, 1314488206080),
   (112955, true, 411845, 1, 254167200),
   (112963, false, 23987, 7, 857267160),
   (112970, true, 1017280, 3, 33734800),
   (112983, false, 38025, 1, 20746440)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints570

#print axioms CongruentPoints570.on_curve
#print axioms CongruentPoints570.indep
#print axioms CongruentPoints570.count
