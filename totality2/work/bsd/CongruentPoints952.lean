/-
  bsd/CongruentPoints952.lean — T39 goal G880: points for congruent curves in 189201–189400 with Tunnell A = 2B
  (n = 189210, 189213, 189221, 189222, 189259, 189278, 189283, 189310, 189318, 189319, 189330, 189335, 189357, 189363, 189366, 189370, 189390, 189394), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints952
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (189210, true, 25038960, 11, 50733545400),
   (189213, true, 878930625169, 90, 824007634442318447),
   (189221, true, 82689577, 2, 751896323661),
   (189222, true, 2203125, 1, 3257998875),
   (189259, false, 85291, 1, 49341480),
   (189278, false, 10982, 9, 1606666600),
   (189283, true, 75679067, 7, 653397406740),
   (189310, true, 247500, 1, 79315500),
   (189318, false, 146882, 1, 45777320),
   (189319, true, 3108843049, 102, 134110201418765),
   (189330, true, 522150, 1, 351628200),
   (189335, false, 70756, 1, 46714122),
   (189357, false, 145676877, 31, 1316207318040),
   (189363, true, 954873, 2, 568149435),
   (189366, false, 174243, 1, 30953799),
   (189370, false, 96549120, 83, 12783473829600),
   (189390, true, 1705690, 3, 82847800),
   (189394, false, 800665664, 1759, 16581472394348400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 18 := rfl

end CongruentPoints952

#print axioms CongruentPoints952.on_curve
#print axioms CongruentPoints952.indep
#print axioms CongruentPoints952.count
