/-
  bsd/CongruentPoints1018.lean — T39 goal G887: points for congruent curves in 202401–202600 with Tunnell A = 2B
  (n = 202402, 202423, 202490, 202495, 202499, 202501, 202559, 202594, 202595), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1018
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (202402, false, 45602, 1, 42110880),
   (202423, true, 20916390625, 318, 621748318540375),
   (202490, false, 151290, 1, 52348800),
   (202495, true, 40644576025, 398, 5032501108344075),
   (202499, true, 397965414025, 244, 250939265186148315),
   (202501, false, 900, 1, 6074970),
   (202559, true, 16236703, 3, 65011758812),
   (202594, false, 44135847, 22, 581709074877),
   (202595, true, 5830434972571225, 60958, 441469511475270570952725)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints1018

#print axioms CongruentPoints1018.on_curve
#print axioms CongruentPoints1018.indep
#print axioms CongruentPoints1018.count
