/-
  bsd/CongruentPoints502.lean — T39 goal G761: points for congruent curves in 99201–99400 with Tunnell A = 2B
  (n = 99202, 99231, 99235, 99242, 99246, 99255, 99294, 99309, 99310, 99353, 99365), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints502
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (99202, true, 132098, 1, 31703520),
   (99231, true, 1590121, 4, 110696885),
   (99235, true, 107494289, 8, 1112547991737),
   (99242, true, 190333, 1, 70855785),
   (99246, false, 1573775, 4, 265447945),
   (99255, false, 97344, 1, 6047496),
   (99294, false, 5600643699, 839, 5213953683287055),
   (99309, false, 345744, 5, 1445617404),
   (99310, false, 68890, 1, 18774600),
   (99353, true, 16593182281729, 4995, 66833385006303730808),
   (99365, true, 119476476, 5, 1305658842474)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints502

#print axioms CongruentPoints502.on_curve
#print axioms CongruentPoints502.indep
#print axioms CongruentPoints502.count
