/-
  bsd/CongruentPoints538.lean — T39 goal G780: points for congruent curves in 106401–106600 with Tunnell A = 2B
  (n = 106426, 106446, 106455, 106463, 106465, 106467, 106491, 106511, 106518, 106559, 106571, 106582, 106590, 106594), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints538
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (106426, false, 499400703, 148, 50885501309439),
   (106446, true, 36085194, 17, 113307509160),
   (106455, false, 849375, 43, 181404756000),
   (106463, true, 26620753761, 410, 3215436195611241),
   (106465, true, 131209456, 33, 703670010596),
   (106467, true, 2463343125, 137, 71493278933700),
   (106491, false, 2616789, 5, 792686916),
   (106511, true, 58544733011209, 10695, 438145679458854788948),
   (106518, true, 46539951078, 323, 9749690259613200),
   (106559, true, 61589837929, 740, 4890873846993717),
   (106571, true, 11407600, 9, 25188551180),
   (106582, true, 40318448, 19, 76504255080),
   (106590, true, 51846685, 19, 250204069225),
   (106594, false, 85172174, 165, 26770863999824)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints538

#print axioms CongruentPoints538.on_curve
#print axioms CongruentPoints538.indep
#print axioms CongruentPoints538.count
