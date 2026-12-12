/-
  bsd/CongruentPoints955.lean — T39 goal G880: points for congruent curves in 189801–190000 with Tunnell A = 2B
  (n = 189805, 189811, 189813, 189818, 189833, 189841, 189854, 189914, 189915, 189926, 189930, 189931, 189934, 189987), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints955
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (189805, true, 859705, 2, 373971675),
   (189811, true, 303740307475, 193, 167353944281302680),
   (189813, true, 1619218075225, 1122, 2037871460165467285),
   (189818, true, 86559380725, 659, 7767940975394565),
   (189833, true, 26323440025, 359, 1575906430294680),
   (189841, true, 6763916167009, 493, 17590865961299981460),
   (189854, true, 801378, 1, 696968448),
   (189914, true, 704788857, 58, 7900902055341),
   (189915, true, 116146965, 7, 1247709117600),
   (189926, true, 348524, 1, 172519380),
   (189930, false, 78650, 3, 478878400),
   (189931, true, 327794203, 41, 1344312876192),
   (189934, true, 2627566, 1, 4248081600),
   (189987, true, 5322688, 1, 12272122520)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints955

#print axioms CongruentPoints955.on_curve
#print axioms CongruentPoints955.indep
#print axioms CongruentPoints955.count
