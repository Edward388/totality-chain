/-
  bsd/CongruentPoints1192.lean — T39 goal G904: points for congruent curves in 237201–237400 with Tunnell A = 2B
  (n = 237243, 237291, 237314, 237315, 237334, 237385, 237399), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1192
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (237243, true, 167739357, 7, 2167239954060),
   (237291, true, 34565389, 5, 200202733088),
   (237314, false, 51842, 9, 4376709008),
   (237315, false, 6084, 1, 18504486),
   (237334, true, 260281834, 7, 4194999027120),
   (237385, true, 1415493165025, 2361, 597961822538626100),
   (237399, true, 17590047014401, 3335, 72937637069588048476)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints1192

#print axioms CongruentPoints1192.on_curve
#print axioms CongruentPoints1192.indep
#print axioms CongruentPoints1192.count
