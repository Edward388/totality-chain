/-
  bsd/CongruentPoints1114.lean — T39 goal G896: points for congruent curves in 221601–221800 with Tunnell A = 2B
  (n = 221605, 221666, 221689, 221705, 221722, 221730, 221746, 221765, 221766, 221799), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1114
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (221605, false, 182405, 1, 53747400),
   (221666, true, 447458, 1, 260006208),
   (221689, true, 62099144809, 366, 13590760753270675),
   (221705, true, 44455614025, 358, 7208655021996675),
   (221722, true, 60871668741, 55, 15017458729581789),
   (221730, true, 907926, 1, 838923624),
   (221746, true, 2044242, 1, 2905549296),
   (221765, true, 452965, 1, 265822200),
   (221766, true, 1124934, 1, 1169723520),
   (221799, true, 4543434025, 87, 284577129596240)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1114

#print axioms CongruentPoints1114.on_curve
#print axioms CongruentPoints1114.indep
#print axioms CongruentPoints1114.count
