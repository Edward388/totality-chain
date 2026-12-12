/-
  bsd/CongruentPoints1076.lean — T39 goal G893: points for congruent curves in 214001–214200 with Tunnell A = 2B
  (n = 214014, 214079, 214085, 214086, 214090, 214115, 214157, 214183), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1076
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (214014, false, 7250718, 7, 20400351264),
   (214079, true, 232897, 1, 44259936),
   (214085, true, 195031435, 21, 2383284135700),
   (214086, true, 123206493, 23, 538535580903),
   (214090, true, 278890, 1, 94388400),
   (214115, true, 1594769660, 67, 50819893441350),
   (214157, false, 21523275, 31, 949558613340),
   (214183, true, 2938182025, 106, 91370107581405)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints1076

#print axioms CongruentPoints1076.on_curve
#print axioms CongruentPoints1076.indep
#print axioms CongruentPoints1076.count
