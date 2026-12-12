/-
  bsd/CongruentPoints32.lean — T39 goal G84: points for congruent curves in 5801–6000 with Tunnell A = 2B
  (n = 5809, 5822, 5829, 5830, 5845, 5849, 5863, 5865, 5869, 5871, 5894, 5910, 5911, 5917, 5918, 5933, 5934, 5962, 5973, 5974, 5986), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints32
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (5809, false, 3600, 1, 273540),
   (5822, true, 1877922, 7, 2543586240),
   (5829, false, 129264507, 149, 69659889012),
   (5830, true, 3089900, 19, 3976701300),
   (5845, false, 6716405, 47, 28578158400),
   (5849, true, 19545241, 47, 64836440760),
   (5863, true, 55095825625, 1311, 12714225530782400),
   (5865, true, 180625, 2, 76115375),
   (5869, false, 2340900, 53, 24968037870),
   (5871, true, 604713, 7, 413623692),
   (5894, false, 7098343, 86, 114590877219),
   (5910, true, 970225, 12, 458916425),
   (5911, true, 2460259201, 572, 75429061348545),
   (5917, true, 573949, 5, 420130668),
   (5918, false, 75779, 5, 34979769),
   (5933, true, 2088025, 8, 2966887005),
   (5934, true, 90988, 1, 27387388),
   (5962, true, 1086338, 7, 1090553640),
   (5973, true, 7962528289, 990, 481617981283913),
   (5974, true, 1429642, 7, 1673172864),
   (5986, false, 4418, 1, 268464)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 21 := rfl

end CongruentPoints32

#print axioms CongruentPoints32.on_curve
#print axioms CongruentPoints32.indep
#print axioms CongruentPoints32.count
