/-
  bsd/CongruentPoints855.lean — T39 goal G870: points for congruent curves in 169801–170000 with Tunnell A = 2B
  (n = 169806, 169849, 169865, 169895, 169898, 169905, 169910, 169945, 169949, 169959, 169995), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints855
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (169806, true, 1048944, 1, 1060137000),
   (169849, true, 77392645641481, 21287, 71495362834650170520),
   (169865, true, 19385748555625, 5877, 81351195797802218500),
   (169895, false, 48400, 1, 35828100),
   (169898, true, 4369833, 2, 9023618955),
   (169905, true, 19850929, 8, 73994787433),
   (169910, true, 278367036025, 812, 134448909108043725),
   (169945, true, 54128241, 16, 236931370761),
   (169949, true, 2218768139809, 2178, 3079089752961323465),
   (169959, true, 4784903929, 88, 318218520217715),
   (169995, true, 1607445, 1, 2026571400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints855

#print axioms CongruentPoints855.on_curve
#print axioms CongruentPoints855.indep
#print axioms CongruentPoints855.count
