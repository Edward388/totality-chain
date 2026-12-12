/-
  bsd/CongruentPoints757.lean — T39 goal G847: points for congruent curves in 150201–150400 with Tunnell A = 2B
  (n = 150202, 150213, 150215, 150226, 150249, 150265, 150285, 150290, 150307, 150311, 150314, 150361, 150365, 150370), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints757
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (150202, false, 307448336, 275, 199098522885288),
   (150213, false, 70557284, 785, 777530859069986),
   (150215, true, 88795060225, 369, 25748076960257300),
   (150226, true, 3011058, 1, 5218401552),
   (150249, false, 67766852, 171, 36162695744702),
   (150265, false, 11025, 1, 15735300),
   (150285, true, 57583350885, 103, 13812709080935700),
   (150290, false, 10620974, 9, 19387191824),
   (150307, false, 357204479, 60, 7681803671681),
   (150311, true, 11025210001, 122, 1133573514410415),
   (150314, true, 5316305569, 2, 387627785473455),
   (150361, true, 10608440717371225, 159432, 1019265381045753422388445),
   (150365, false, 20164, 13, 3608458134),
   (150370, false, 99275, 3, 425257525)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints757

#print axioms CongruentPoints757.on_curve
#print axioms CongruentPoints757.indep
#print axioms CongruentPoints757.count
