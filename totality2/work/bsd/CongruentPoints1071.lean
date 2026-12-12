/-
  bsd/CongruentPoints1071.lean — T39 goal G892: points for congruent curves in 213001–213200 with Tunnell A = 2B
  (n = 213005, 213007, 213026, 213095, 213099, 213135, 213142), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1071
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (213005, true, 61578831948180625, 148066, 15236835080464405697732625),
   (213007, true, 14157430225, 178, 1480801635921615),
   (213026, false, 245134, 5, 2633988336),
   (213095, true, 36372775, 13, 30774945300),
   (213099, true, 58555539, 5, 446217938712),
   (213135, true, 376388385025, 723, 220568159463831100),
   (213142, false, 4055591, 30, 386226029827)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints1071

#print axioms CongruentPoints1071.on_curve
#print axioms CongruentPoints1071.indep
#print axioms CongruentPoints1071.count
