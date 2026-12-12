/-
  bsd/CongruentPoints994.lean — T39 goal G884: points for congruent curves in 197601–197800 with Tunnell A = 2B
  (n = 197615, 197655, 197670, 197686, 197701, 197709, 197735, 197765, 197769, 197771), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints994
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (197615, true, 2759742670762009, 87171, 121637752966677538450448),
   (197655, false, 1089, 1, 6522516),
   (197670, true, 202005, 1, 18708075),
   (197686, false, 922082, 3, 1461104792),
   (197701, false, 1552849123, 1319, 13553724746647596),
   (197709, true, 3743067, 1, 7231605444),
   (197735, true, 399375, 1, 219283500),
   (197765, false, 195364, 1, 13579566),
   (197769, false, 975, 1, 6175260),
   (197771, false, 99029691, 23, 335796972720)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints994

#print axioms CongruentPoints994.on_curve
#print axioms CongruentPoints994.indep
#print axioms CongruentPoints994.count
