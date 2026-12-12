/-
  bsd/CongruentPoints777.lean — T39 goal G851: points for congruent curves in 154201–154400 with Tunnell A = 2B
  (n = 154201, 154218, 154230, 154245, 154249, 154289, 154290, 154294, 154354), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints777
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (154201, false, 89401, 1, 37566360),
   (154218, true, 9356268, 1, 28615080780),
   (154230, false, 112896, 1, 35306208),
   (154245, false, 47982480, 31, 971492967900),
   (154249, false, 15179328, 137, 11279342769816),
   (154289, false, 19600, 1, 21425460),
   (154290, true, 347500, 1, 183549500),
   (154294, false, 14212879978, 337, 1221910213060944),
   (154354, false, 7561661150, 1221, 19999688158832480)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints777

#print axioms CongruentPoints777.on_curve
#print axioms CongruentPoints777.indep
#print axioms CongruentPoints777.count
