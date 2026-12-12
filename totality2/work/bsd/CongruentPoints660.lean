/-
  bsd/CongruentPoints660.lean — T39 goal G836: points for congruent curves in 130801–131000 with Tunnell A = 2B
  (n = 130845, 130910, 130913, 130921, 130938, 130942), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints660
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (130845, true, 70237596, 23, 99983217906),
   (130910, true, 176890, 1, 50034600),
   (130913, false, 150553143, 83, 10910547669840),
   (130921, true, 1258432, 3, 495736136),
   (130938, true, 21639798, 11, 68567910480),
   (130942, true, 147392, 1, 25977840)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints660

#print axioms CongruentPoints660.on_curve
#print axioms CongruentPoints660.indep
#print axioms CongruentPoints660.count
