/-
  bsd/HeegnerBig19.lean — T39 goal G853 (G853c): generators for the 5 n of a2_heeg 31953221 whose Heegner point
  has trivial 2-descent image (ellheegner, then ellsaturation at primes ≤ 100 in tools/pari_sat5.gp, a2_half 32012479
  — PARI is a search tool only). Lean 4 core, rfl, with HeegnerBigDefs.nontrivC:
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) of the point differs from every torsion image
  n: 2807, 3247, 3262, 3462, 3845.
-/
import bsd.HeegnerBigDefs

namespace HeegnerBig19
open CongruentPoints5 Rank2Cert HeegnerBigDefs

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (2807, false, 509820052903, 13577, 63122479748309520),
   (3247, false, 14140655777, 2121, 435442297073680),
   (3262, false, 1515696350, 1009, 115040928191280),
   (3462, false, 2190006150, 889, 76754589074640),
   (3845, false, 1234962944369320205, 18366893, 440735808087436483308008400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontrivC n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 5 := rfl

end HeegnerBig19

#print axioms HeegnerBig19.on_curve
#print axioms HeegnerBig19.indep
#print axioms HeegnerBig19.count
