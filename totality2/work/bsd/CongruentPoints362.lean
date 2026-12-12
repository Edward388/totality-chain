/-
  bsd/CongruentPoints362.lean — T39 goal G514: points for congruent curves in 71201–71400 with Tunnell A = 2B
  (n = 71205, 71214, 71239, 71247, 71285, 71299, 71305, 71310, 71335, 71337, 71346, 71362, 71385), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints362
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (71205, true, 99405, 1, 21869100),
   (71214, true, 99372, 1, 21847644),
   (71239, true, 7214973481, 311, 181771901876760),
   (71247, true, 190692310512, 239, 83253182669108100),
   (71285, true, 19950150025, 264, 2729081072109275),
   (71299, true, 103933, 1, 24379152),
   (71305, true, 1203409, 3, 1116763552),
   (71310, false, 587814, 29, 45977519016),
   (71335, true, 180795989440, 1053, 69127386878072600),
   (71337, true, 251429824, 35, 3738255099832),
   (71346, false, 11154, 7, 369214560),
   (71362, false, 28036431, 20, 28397956503),
   (71385, false, 67335, 1, 6150600)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints362

#print axioms CongruentPoints362.on_curve
#print axioms CongruentPoints362.indep
#print axioms CongruentPoints362.count
