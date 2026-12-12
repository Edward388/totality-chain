/-
  bsd/CongruentPoints1149.lean — T39 goal G900: points for congruent curves in 228601–228800 with Tunnell A = 2B
  (n = 228603, 228649, 228665, 228666, 228774), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1149
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (228603, true, 8656627681, 70, 798649854708329),
   (228649, true, 83405928072714025, 243323, 23768304853645873601061660),
   (228665, true, 525625, 1, 343128000),
   (228666, false, 27082362, 17, 313702518528),
   (228774, true, 229957, 1, 11171069)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 5 := rfl

end CongruentPoints1149

#print axioms CongruentPoints1149.on_curve
#print axioms CongruentPoints1149.indep
#print axioms CongruentPoints1149.count
