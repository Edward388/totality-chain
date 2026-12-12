/-
  bsd/CongruentPoints842.lean — T39 goal G869: points for congruent curves in 167201–167400 with Tunnell A = 2B
  (n = 167217, 167239, 167277, 167315, 167354, 167362), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints842
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (167217, false, 1565001, 5, 4849416432),
   (167239, true, 48673625641, 537, 1452121403459120),
   (167277, true, 855625, 2, 493284925),
   (167315, true, 43951525, 9, 277182541900),
   (167354, true, 221804, 1, 68556180),
   (167362, true, 182782018, 33, 187125692480)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints842

#print axioms CongruentPoints842.on_curve
#print axioms CongruentPoints842.indep
#print axioms CongruentPoints842.count
