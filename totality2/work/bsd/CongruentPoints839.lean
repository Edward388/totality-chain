/-
  bsd/CongruentPoints839.lean — T39 goal G869: points for congruent curves in 166601–166800 with Tunnell A = 2B
  (n = 166605, 166621, 166665, 166697, 166713, 166799), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints839
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (166605, false, 7068605, 21, 194434910900),
   (166621, false, 1987453, 31, 225718991784),
   (166665, true, 2098624, 3, 2126263832),
   (166697, true, 148081664792161, 11685, 1780575140677043293784),
   (166713, true, 18622263, 7, 72217019160),
   (166799, true, 14011220161, 119, 1634757119542560)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints839

#print axioms CongruentPoints839.on_curve
#print axioms CongruentPoints839.indep
#print axioms CongruentPoints839.count
