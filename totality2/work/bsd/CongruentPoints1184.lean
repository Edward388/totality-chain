/-
  bsd/CongruentPoints1184.lean — T39 goal G903: points for congruent curves in 235601–235800 with Tunnell A = 2B
  (n = 235626, 235631, 235658, 235662, 235686, 235718, 235730, 235761, 235770), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1184
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (235626, true, 309174, 1, 111302640),
   (235631, true, 59207644, 15, 202815784522),
   (235658, false, 7814028842, 457, 4295446336045920),
   (235662, true, 523362553, 34, 10223098890515),
   (235686, true, 9761004, 5, 24313044492),
   (235718, true, 2486512, 3, 2045156120),
   (235730, true, 254320, 1, 48133800),
   (235761, false, 229837961, 43, 5615546374520),
   (235770, true, 1854405, 1, 2504771325)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints1184

#print axioms CongruentPoints1184.on_curve
#print axioms CongruentPoints1184.indep
#print axioms CongruentPoints1184.count
