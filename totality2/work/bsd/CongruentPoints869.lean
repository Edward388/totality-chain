/-
  bsd/CongruentPoints869.lean — T39 goal G872: points for congruent curves in 172601–172800 with Tunnell A = 2B
  (n = 172601, 172639, 172645, 172653, 172679, 172691, 172699, 172726, 172730, 172749, 172753, 172759, 172777), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints869
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (172601, true, 1221025, 2, 1112842185),
   (172639, false, 7352239, 7, 11344489680),
   (172645, true, 406780, 1, 234915450),
   (172653, true, 19922032, 9, 63328562180),
   (172679, true, 42825082716, 139, 8835382555618710),
   (172691, true, 1922229738025, 14, 2665065808722910515),
   (172699, true, 872014693, 49, 22653004927608),
   (172726, true, 3068332, 1, 5366168556),
   (172730, true, 250470, 1, 90776400),
   (172749, false, 204005444, 35, 803382466454),
   (172753, false, 19126863, 11, 36877934100),
   (172759, true, 4715103902041, 1751, 10173705593023812840),
   (172777, true, 286754337, 16, 4797733974705)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints869

#print axioms CongruentPoints869.on_curve
#print axioms CongruentPoints869.indep
#print axioms CongruentPoints869.count
