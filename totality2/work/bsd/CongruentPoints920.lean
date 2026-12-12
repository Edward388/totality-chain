/-
  bsd/CongruentPoints920.lean — T39 goal G877: points for congruent curves in 182801–183000 with Tunnell A = 2B
  (n = 182811, 182823, 182830, 182845, 182886, 182895, 182910, 182991), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints920
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (182811, true, 201243, 1, 37743552),
   (182823, true, 274796863548, 143, 144038125815899310),
   (182830, true, 412720556025625, 198, 8384634772688047052125),
   (182845, true, 741350455102581025, 201498, 638283417612023457518458825),
   (182886, false, 79202, 1, 46392472),
   (182895, true, 56343940092376225, 18018, 13374285175471310500721975),
   (182910, true, 191646, 1, 25041744),
   (182991, true, 3401815048801, 1344, 6244621780183840495)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints920

#print axioms CongruentPoints920.on_curve
#print axioms CongruentPoints920.indep
#print axioms CongruentPoints920.count
