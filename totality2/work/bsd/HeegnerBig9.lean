/-
  bsd/HeegnerBig9.lean — T39 goal G853 (G853c): generators for the 7 n of a2_heeg 31953221 whose Heegner point
  has trivial 2-descent image (ellheegner, then ellsaturation at primes ≤ 100 in tools/pari_sat8.gp, a2_half 31997372
  — PARI is a search tool only). Lean 4 core, rfl, with HeegnerBigDefs.nontrivC:
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) of the point differs from every torsion image
  n: 1967, 2045, 3143, 3205, 4063, 5045, 7006.
-/
import bsd.HeegnerBigDefs

namespace HeegnerBig9
open CongruentPoints5 Rank2Cert HeegnerBigDefs

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (1967, false, 259347376400, 12419, 80157204677964540),
   (2045, false, 485211005, 623, 13836495907800),
   (3143, false, 56309113791418481, 4507845, 7151953887383983846812728),
   (3205, false, 737122568405, 15849, 277916325188975200),
   (4063, false, 48289693553, 4809, 17712832831809200),
   (5045, false, 606867831674857805, 10972133, 18965451848318292207563400),
   (7006, false, 14744606911, 1834, 2232115373098815)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontrivC n (img n (s, a, b, c))) = true := rfl
theorem count : pts.length = 7 := rfl

end HeegnerBig9

#print axioms HeegnerBig9.on_curve
#print axioms HeegnerBig9.indep
#print axioms HeegnerBig9.count
