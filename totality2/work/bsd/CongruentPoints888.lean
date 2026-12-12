/-
  bsd/CongruentPoints888.lean — T39 goal G874: points for congruent curves in 176401–176600 with Tunnell A = 2B
  (n = 176403, 176421, 176426, 176430, 176470, 176494, 176495, 176521, 176523, 176527, 176561, 176586, 176593), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints888
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (176403, true, 108899452, 21, 795238248230),
   (176421, false, 88506432, 173, 49667108962968),
   (176426, true, 32898144663700849, 398782, 3115911083412976089626775),
   (176430, false, 343220, 9, 8369865100),
   (176470, false, 176400, 1, 2087400),
   (176494, true, 174023084, 25, 1775557526052),
   (176495, true, 6889830025, 82, 563342751111075),
   (176521, true, 28062424054628041, 362040, 2660184463323295053452411),
   (176523, true, 77268988729, 650, 5615989625841317),
   (176527, true, 702972352, 57, 10777269636440),
   (176561, true, 15208732, 1, 59307585414),
   (176586, true, 180918, 1, 16738848),
   (176593, true, 13834234100998441, 17115, 1627157696319168707726864)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints888

#print axioms CongruentPoints888.on_curve
#print axioms CongruentPoints888.indep
#print axioms CongruentPoints888.count
