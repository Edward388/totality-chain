/-
  bsd/CongruentPoints248.lean — T39 goal G319: points for congruent curves in 48401–48600 with Tunnell A = 2B
  (n = 48405, 48410, 48435, 48455, 48462, 48490, 48495, 48505, 48507, 48514, 48517, 48518, 48534, 48547, 48570, 48581, 48597), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints248
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (48405, true, 7273531225, 288, 517257566229725),
   (48410, true, 90846, 1, 23170056),
   (48435, false, 67335, 2, 47139525),
   (48455, false, 35288055, 119, 4070720768400),
   (48462, false, 134345766, 445, 111222022230648),
   (48490, true, 1391290, 3, 1558244800),
   (48495, true, 11266552380, 433, 706202112297150),
   (48505, true, 26435225, 16, 119989486275),
   (48507, true, 7065853, 11, 10457462440),
   (48514, true, 3532736, 7, 4911801840),
   (48517, true, 87725, 1, 21647340),
   (48518, true, 554367025, 26, 13029707666295),
   (48534, false, 1550883, 13, 10030367079),
   (48547, true, 7070208689828089, 381600, 9296206893384278691187),
   (48570, true, 75645, 1, 15950025),
   (48581, true, 60976629, 25, 412922116992),
   (48597, true, 22862361456, 665, 1179313290044604)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 17 := rfl

end CongruentPoints248

#print axioms CongruentPoints248.on_curve
#print axioms CongruentPoints248.indep
#print axioms CongruentPoints248.count
