/-
  bsd/CongruentPoints152.lean — T39 goal G213: points for congruent curves in 29201–29400 with Tunnell A = 2B
  (n = 29206, 29211, 29219, 29222, 29226, 29233, 29245, 29246, 29255, 29261, 29265, 29274, 29281, 29289, 29294, 29314, 29318, 29319, 29323, 29326, 29341, 29342, 29359, 29370, 29382, 29391, 29395), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints152
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (29206, true, 25087954, 29, 25589713080),
   (29211, true, 3905643, 11, 3283902972),
   (29219, true, 2715781, 1, 4475246700),
   (29222, true, 2628422, 1, 4261041840),
   (29226, true, 35574, 1, 3825360),
   (29233, true, 255025, 1, 127938720),
   (29245, true, 465953060490927025, 3867642, 109506676532883865276191425),
   (29246, true, 1524258, 7, 641187072),
   (29255, true, 38331766225, 418, 7437759419933775),
   (29261, true, 3613661, 7, 6305582520),
   (29265, false, 45990015, 151, 4514401935000),
   (29274, true, 485809, 4, 89874665),
   (29281, true, 58081, 1, 12088560),
   (29289, true, 21996039, 7, 102941462520),
   (29294, true, 169362, 1, 68648064),
   (29314, false, 1936, 1, 1287000),
   (29318, true, 364194145225, 3344, 95716347515772165),
   (29319, true, 3706706928961, 10385, 3724022481103645084),
   (29323, true, 141148, 1, 51871890),
   (29326, true, 4027122, 7, 7549511376),
   (29341, false, 272484, 5, 355501314),
   (29342, true, 167042, 1, 67209840),
   (29359, true, 462637081, 78, 9179276877685),
   (29370, true, 356445, 1, 212084775),
   (29382, false, 4418, 1, 1930760),
   (29391, true, 177044497, 44, 2230738777351),
   (29395, true, 37845, 1, 4637100)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 27 := rfl

end CongruentPoints152

#print axioms CongruentPoints152.on_curve
#print axioms CongruentPoints152.indep
#print axioms CongruentPoints152.count
