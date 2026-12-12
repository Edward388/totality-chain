/-
  bsd/CongruentPoints925.lean — T39 goal G877: points for congruent curves in 183801–184000 with Tunnell A = 2B
  (n = 183805, 183815, 183854, 183855, 183885, 183891, 183913, 183929, 183931, 183937, 183981, 183985, 183989, 183998), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints925
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (183805, true, 340605, 1, 167353200),
   (183815, true, 121177054722025, 1414, 1333916336265937332525),
   (183854, true, 184525, 1, 6753615),
   (183855, true, 240975, 1, 76469400),
   (183885, false, 908679515, 103, 52037695456300),
   (183891, false, 156816, 1, 38033820),
   (183913, true, 198025, 1, 32670120),
   (183929, true, 175284337, 28, 1319365204599),
   (183931, false, 87131, 1, 47814360),
   (183937, false, 142129, 5, 1732777956),
   (183981, false, 176400, 1, 21952980),
   (183985, true, 43678039, 15, 92073306212),
   (183989, true, 184093, 1, 2654652),
   (183998, true, 386671797, 19, 7490477160885)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints925

#print axioms CongruentPoints925.on_curve
#print axioms CongruentPoints925.indep
#print axioms CongruentPoints925.count
