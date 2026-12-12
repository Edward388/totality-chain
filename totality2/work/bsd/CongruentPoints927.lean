/-
  bsd/CongruentPoints927.lean — T39 goal G878: points for congruent curves in 184201–184400 with Tunnell A = 2B
  (n = 184215, 184254, 184261, 184267, 184281, 184295, 184303, 184314, 184317, 184345, 184366, 184395), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints927
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (184215, true, 3550372225, 89, 192856446876700),
   (184254, true, 240429, 1, 75735135),
   (184261, false, 467506052, 399, 634187494066022),
   (184267, true, 11909138641, 90, 1289385065032561),
   (184281, true, 212097, 1, 48358116),
   (184295, true, 325509385095, 1213, 102736400179808100),
   (184303, true, 537103, 1, 369728520),
   (184314, true, 2956113, 4, 351777447),
   (184317, true, 659883, 1, 514708740),
   (184345, true, 133617281, 4, 1544145101121),
   (184366, false, 78400, 1, 46722480),
   (184395, true, 18837405, 1, 81754337700)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints927

#print axioms CongruentPoints927.on_curve
#print axioms CongruentPoints927.indep
#print axioms CongruentPoints927.count
