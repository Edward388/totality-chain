/-
  bsd/CongruentPoints965.lean — T39 goal G881: points for congruent curves in 191801–192000 with Tunnell A = 2B
  (n = 191845, 191869, 191893, 191913, 191919, 191935, 191955, 191971, 191987), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints965
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (191845, true, 3757905, 4, 4202590425),
   (191869, false, 119542212, 43, 3652004324598),
   (191893, true, 18051803449, 70, 2422093737712293),
   (191913, true, 771273, 2, 65558205),
   (191919, true, 639198273, 29, 15636757388868),
   (191935, true, 432254578677289, 16074, 8927550485230178811763),
   (191955, true, 202005, 1, 28280700),
   (191971, false, 4258345023, 592, 4381550276312481),
   (191987, true, 6226201759634014162225, 7091444, 491285857762693006872652506229335)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints965

#print axioms CongruentPoints965.on_curve
#print axioms CongruentPoints965.indep
#print axioms CongruentPoints965.count
