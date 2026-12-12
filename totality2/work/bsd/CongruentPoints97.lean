/-
  bsd/CongruentPoints97.lean — T39 goal G155: points for congruent curves in 18201–18400 with Tunnell A = 2B
  (n = 18205, 18219, 18221, 18245, 18265, 18285, 18286, 18290, 18299, 18319, 18330, 18335, 18343, 18349, 18354, 18358, 18363, 18377, 18382, 18389, 18390), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints97
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (18205, true, 459888025, 158, 1509453825675),
   (18219, false, 2742336, 13, 2318342040),
   (18221, true, 3171961, 4, 5625350835),
   (18245, false, 18605, 9, 201562300),
   (18265, false, 451584, 5, 45469536),
   (18285, true, 5471036565, 179, 402346230165000),
   (18286, true, 196882, 1, 86981664),
   (18290, true, 53100, 1, 11487300),
   (18299, true, 15923349, 7, 63439825800),
   (18319, true, 402870747841, 119, 255710470927854720),
   (18330, true, 25328394, 37, 17310148128),
   (18335, true, 37249, 1, 6257832),
   (18343, true, 25857, 1, 2930460),
   (18349, false, 56699, 7, 213663780),
   (18354, true, 212268, 1, 97431012),
   (18358, false, 108578, 3, 41035960),
   (18363, false, 59434203, 241, 8209572885360),
   (18377, true, 931225, 7, 229029240),
   (18382, true, 3513571266898225, 28138, 208266502852758474322185),
   (18389, true, 62197, 1, 14818056),
   (18390, false, 1361610, 23, 11240035200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 21 := rfl

end CongruentPoints97

#print axioms CongruentPoints97.on_curve
#print axioms CongruentPoints97.indep
#print axioms CongruentPoints97.count
