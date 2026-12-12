/-
  bsd/CongruentPoints1140.lean — T39 goal G899: points for congruent curves in 226801–227000 with Tunnell A = 2B
  (n = 226806, 226831, 226951, 226954), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1140
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (226806, false, 10918806, 7, 6843638880),
   (226831, true, 15253485025, 183, 1633651261181560),
   (226951, true, 10428622867355641, 83647, 1052559240113996518899840),
   (226954, true, 535717, 1, 355180371)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 4 := rfl

end CongruentPoints1140

#print axioms CongruentPoints1140.on_curve
#print axioms CongruentPoints1140.indep
#print axioms CongruentPoints1140.count
