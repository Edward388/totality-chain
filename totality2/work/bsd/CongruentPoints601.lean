/-
  bsd/CongruentPoints601.lean — T39 goal G806: points for congruent curves in 119001–119200 with Tunnell A = 2B
  (n = 119041, 119045, 119051, 119069, 119094, 119177, 119190, 119195, 119197), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints601
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (119041, true, 4095349547809, 2700, 8099541191839148623),
   (119045, true, 658637749225, 1332, 506297520510116725),
   (119051, false, 79524, 1, 24983790),
   (119069, true, 595806359631025, 38522, 13888894256527789882815),
   (119094, true, 127308, 1, 16051932),
   (119177, false, 1317904, 5, 3067567356),
   (119190, true, 48987090, 13, 312537634200),
   (119195, false, 3844, 1, 7386246),
   (119197, true, 312826557481, 540, 173883354771454379)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints601

#print axioms CongruentPoints601.on_curve
#print axioms CongruentPoints601.indep
#print axioms CongruentPoints601.count
