/-
  bsd/CongruentPoints963.lean — T39 goal G881: points for congruent curves in 191401–191600 with Tunnell A = 2B
  (n = 191406, 191470, 191478, 191499, 191509, 191545, 191549, 191598), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints963
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (191406, true, 1005100, 1, 989219420),
   (191470, true, 45410748430, 447, 5213306843023600),
   (191478, false, 10075343, 12, 81468505385),
   (191499, false, 13475, 1, 22174460),
   (191509, true, 1255225732597225, 78642, 14727158299771738740845),
   (191545, true, 859705, 1, 777084000),
   (191549, false, 16317, 1, 24379152),
   (191598, true, 23365650, 1, 112941148320)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints963

#print axioms CongruentPoints963.on_curve
#print axioms CongruentPoints963.indep
#print axioms CongruentPoints963.count
