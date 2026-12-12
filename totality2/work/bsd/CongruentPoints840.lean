/-
  bsd/CongruentPoints840.lean — T39 goal G869: points for congruent curves in 166801–167000 with Tunnell A = 2B
  (n = 166810, 166817, 166830, 166866, 166870, 166873, 166895, 166899, 166901, 166911, 166957, 166961, 166998), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints840
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (166810, false, 84413315, 27, 804225437225),
   (166817, true, 185983, 1, 35462280),
   (166830, true, 18629350, 1, 80404274600),
   (166866, true, 272832, 1, 112747824),
   (166870, true, 75258370, 17, 501220744200),
   (166873, true, 319225, 1, 153756840),
   (166895, true, 91751439025, 612, 20344048639310825),
   (166899, true, 82908147, 1, 754909573824),
   (166901, true, 152315073, 28, 962174578527),
   (166911, false, 3887, 4, 166499047),
   (166957, false, 103684, 5, 1343589114),
   (166961, false, 349369375, 2884, 25956608817257775),
   (166998, false, 71735118, 53, 3926364460200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints840

#print axioms CongruentPoints840.on_curve
#print axioms CongruentPoints840.indep
#print axioms CongruentPoints840.count
