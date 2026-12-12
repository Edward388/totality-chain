/-
  bsd/CongruentPoints313.lean — T39 goal G388: points for congruent curves in 61401–61600 with Tunnell A = 2B
  (n = 61405, 61415, 61418, 61439, 61459, 61485, 61502, 61503, 61534, 61535, 61537, 61574, 61579, 61594), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints313
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (61405, false, 67600, 61, 59406878700),
   (61415, true, 253960563025, 201, 127976047492822100),
   (61418, true, 206082, 1, 89302200),
   (61439, false, 120127, 37, 29151939852),
   (61459, true, 5972971225, 148, 449743829427555),
   (61485, false, 2954563299, 1523, 7750369645818876),
   (61502, false, 214302382, 547, 269369201626560),
   (61503, false, 1240734713, 177, 51927027781420),
   (61534, false, 1294139, 5, 946143891),
   (61535, true, 3940225, 8, 248234175),
   (61537, true, 555025, 3, 27085220),
   (61574, false, 21165714, 19, 31238877000),
   (61579, true, 6002332, 3, 14642688914),
   (61594, true, 62192, 1, 2145624)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints313

#print axioms CongruentPoints313.on_curve
#print axioms CongruentPoints313.indep
#print axioms CongruentPoints313.count
