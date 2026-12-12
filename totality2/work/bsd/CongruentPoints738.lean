/-
  bsd/CongruentPoints738.lean — T39 goal G845: points for congruent curves in 146401–146600 with Tunnell A = 2B
  (n = 146415, 146433, 146447, 146471, 146489, 146546, 146595), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints738
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (146415, true, 3682669225, 39, 223073788989700),
   (146433, true, 314608, 1, 156183580),
   (146447, true, 1756029025, 89, 55245070553520),
   (146471, true, 12411620598169, 8517, 22602202602654214540),
   (146489, true, 2976466249, 103, 138494413174440),
   (146546, true, 7457522, 7, 5496676464),
   (146595, true, 16467505, 8, 54919129175)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints738

#print axioms CongruentPoints738.on_curve
#print axioms CongruentPoints738.indep
#print axioms CongruentPoints738.count
