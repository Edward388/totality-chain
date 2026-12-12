/-
  bsd/CongruentPoints188.lean — T39 goal G252: points for congruent curves in 36401–36600 with Tunnell A = 2B
  (n = 36401, 36403, 36411, 36431, 36462, 36478, 36490, 36498, 36519, 36537, 36543, 36545, 36565, 36570, 36582, 36586), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints188
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (36401, false, 2859481, 13, 9210538800),
   (36403, false, 1475, 7, 68506080),
   (36411, true, 1311025, 6, 28055935),
   (36431, true, 111537, 1, 35207136),
   (36462, true, 6213428650, 289, 426914410831480),
   (36478, false, 6968884, 1285, 159007968565836),
   (36490, false, 705600, 13, 5146100400),
   (36498, true, 917301, 5, 90233451),
   (36519, true, 38332, 1, 2280754),
   (36537, true, 125913, 1, 42756840),
   (36543, true, 203127785809, 2310, 25642352095973873),
   (36545, true, 423151551001, 858, 274703620618536949),
   (36565, false, 420959, 12, 3405301361),
   (36570, false, 1145814, 11, 4575054384),
   (36582, true, 3313674, 5, 5797759968),
   (36586, true, 1996236, 7, 1240712220)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints188

#print axioms CongruentPoints188.on_curve
#print axioms CongruentPoints188.indep
#print axioms CongruentPoints188.count
