/-
  bsd/CongruentPoints968.lean — T39 goal G882: points for congruent curves in 192401–192600 with Tunnell A = 2B
  (n = 192406, 192435, 192437, 192441, 192451, 192454, 192530, 192559, 192567), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints968
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (192406, false, 126777874, 89, 17100646581720),
   (192435, false, 88935, 2, 228014325),
   (192437, true, 142980691, 15, 1629407954636),
   (192441, true, 61613664841, 51, 15293300822276860),
   (192451, true, 2849308, 3, 3818934658),
   (192454, false, 164738, 1, 40384344),
   (192530, true, 285136930, 21, 4596407311600),
   (192559, true, 197599249, 31, 974126484240),
   (192567, false, 108900, 1, 52409610)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints968

#print axioms CongruentPoints968.on_curve
#print axioms CongruentPoints968.indep
#print axioms CongruentPoints968.count
