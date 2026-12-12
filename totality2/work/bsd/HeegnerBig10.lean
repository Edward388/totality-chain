/-
  bsd/HeegnerBig10.lean — T39 goal G853 (G853c): generators for the 1 n of a2_heeg 31953221 whose Heegner point
  has trivial 2-descent image (ellheegner, then ellsaturation at primes ≤ 100 in tools/pari_sat9005.gp, a2_half 31998900
  — PARI is a search tool only). Lean 4 core, rfl, with HeegnerBigDefs.nontrivC:
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) of the point differs from every torsion image
  n: 9005.
-/
import bsd.HeegnerBigDefs

namespace HeegnerBig10
open CongruentPoints5 Rank2Cert HeegnerBigDefs

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (9005, false, 128602882029585345605, 119510069, 20286008382758857141719663600)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontrivC n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 1 := rfl

end HeegnerBig10

#print axioms HeegnerBig10.on_curve
#print axioms HeegnerBig10.indep
#print axioms HeegnerBig10.count
