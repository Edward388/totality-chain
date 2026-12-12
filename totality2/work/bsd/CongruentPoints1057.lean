/-
  bsd/CongruentPoints1057.lean — T39 goal G891: points for congruent curves in 210201–210400 with Tunnell A = 2B
  (n = 210243, 210246, 210255, 210270, 210301, 210315, 210386), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1057
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (210243, true, 5294301, 5, 1461227076),
   (210246, false, 51842, 1, 46392472),
   (210255, true, 1356225, 2, 1239068025),
   (210270, false, 729620, 3, 1491499900),
   (210301, false, 310438219, 41, 2979773263740),
   (210315, false, 359413879349, 1633, 258116232033581824),
   (210386, true, 6016514, 5, 7165757088)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints1057

#print axioms CongruentPoints1057.on_curve
#print axioms CongruentPoints1057.indep
#print axioms CongruentPoints1057.count
