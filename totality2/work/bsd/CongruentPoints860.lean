/-
  bsd/CongruentPoints860.lean — T39 goal G871: points for congruent curves in 170801–171000 with Tunnell A = 2B
  (n = 170805, 170821, 170833, 170839, 170877, 170886, 170890, 170913, 170945, 170959, 170962, 170966, 170969), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints860
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (170805, true, 191691, 1, 38096064),
   (170821, true, 11334492, 7, 25730281746),
   (170833, true, 61295051233, 174, 15121207222877015),
   (170839, true, 20769028863025, 3507, 94165181339021685640),
   (170877, false, 7882923, 7, 7924453020),
   (170886, false, 7646770752, 241, 553312203988752),
   (170890, false, 50410, 7, 1880023200),
   (170913, true, 174087, 1, 13806900),
   (170945, true, 1616624, 1, 2043957468),
   (170959, true, 11237823, 7, 25111888152),
   (170962, true, 17865529, 10, 21921004083),
   (170966, false, 132098, 3, 557178056),
   (170969, true, 1660894605049, 127, 2140486598336561160)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints860

#print axioms CongruentPoints860.on_curve
#print axioms CongruentPoints860.indep
#print axioms CongruentPoints860.count
