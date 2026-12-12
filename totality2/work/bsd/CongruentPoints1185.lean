/-
  bsd/CongruentPoints1185.lean — T39 goal G903: points for congruent curves in 235801–236000 with Tunnell A = 2B
  (n = 235815, 235865, 235887, 235911, 235914, 235921, 235942), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1185
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (235815, true, 31048975, 1, 173004888700),
   (235865, true, 70312477225, 372, 16513795453827925),
   (235887, true, 1612049212225, 903, 2032140896826484240),
   (235911, true, 603612, 1, 431660826),
   (235914, true, 3661218, 1, 6990929352),
   (235921, false, 401847912927, 2516, 911798233650174513),
   (235942, true, 124813850, 23, 4071300240)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints1185

#print axioms CongruentPoints1185.on_curve
#print axioms CongruentPoints1185.indep
#print axioms CongruentPoints1185.count
