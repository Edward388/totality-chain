/-
  bsd/CongruentPoints967.lean — T39 goal G882: points for congruent curves in 192201–192400 with Tunnell A = 2B
  (n = 192221, 192234, 192257, 192270, 192318), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints967
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (192221, false, 3134773775, 312, 1032835933421495),
   (192234, true, 267781962, 17, 4286653647696),
   (192257, true, 2474432, 1, 3880595880),
   (192270, false, 14400, 1, 23007600),
   (192318, true, 212268, 1, 41392260)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 5 := rfl

end CongruentPoints967

#print axioms CongruentPoints967.on_curve
#print axioms CongruentPoints967.indep
#print axioms CongruentPoints967.count
