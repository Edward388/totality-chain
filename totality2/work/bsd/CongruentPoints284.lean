/-
  bsd/CongruentPoints284.lean — T39 goal G357: points for congruent curves in 55601–55800 with Tunnell A = 2B
  (n = 55614, 55618, 55627, 55671, 55681, 55685, 55695, 55705, 55729, 55731, 55734, 55790, 55794, 55795), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints284
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (55614, true, 94302, 1, 23386896),
   (55618, true, 678968968763089, 36340, 17588094287302516316313),
   (55627, true, 1940474074081, 3650, 2498199285020874729),
   (55671, true, 53666844, 31, 30992602410),
   (55681, true, 1553069281, 49, 60977722252320),
   (55685, true, 379260, 1, 231032550),
   (55695, true, 103390144, 7, 1050914450872),
   (55705, false, 1002001, 17, 16083599532),
   (55729, false, 3887, 1, 3466008),
   (55731, false, 242064, 37, 37537314660),
   (55734, false, 26934, 1, 8007840),
   (55790, false, 7056, 1, 4648728),
   (55794, false, 305762, 3, 220254992),
   (55795, true, 59405, 1, 4970400)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints284

#print axioms CongruentPoints284.on_curve
#print axioms CongruentPoints284.indep
#print axioms CongruentPoints284.count
