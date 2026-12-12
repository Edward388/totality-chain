/-
  bsd/CongruentPoints812.lean — T39 goal G857: points for congruent curves in 161201–161400 with Tunnell A = 2B
  (n = 161202, 161205, 161230, 161231, 161249, 161265, 161283, 161285, 161351, 161355, 161398), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints812
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (161202, true, 16200801, 10, 6496521201),
   (161205, true, 21406275, 7, 92050665300),
   (161230, true, 62580519316225, 18126, 263589947209403906975),
   (161231, true, 56806369, 7, 423988809840),
   (161249, true, 131843457, 28, 429763571649),
   (161265, false, 37479, 1, 30365244),
   (161283, true, 1121245225, 82, 9537196661965),
   (161285, true, 43727602909225, 11926, 246173438611410714675),
   (161351, true, 13147144921, 127, 1477636339105080),
   (161355, false, 155310155, 43, 3174567496100),
   (161398, true, 507375625, 52, 5829034839525)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints812

#print axioms CongruentPoints812.on_curve
#print axioms CongruentPoints812.indep
#print axioms CongruentPoints812.count
