/-
  bsd/CongruentPoints773.lean — T39 goal G848: points for congruent curves in 153401–153600 with Tunnell A = 2B
  (n = 153417, 153426, 153430, 153439, 153454, 153502, 153510, 153546), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints773
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (153417, true, 75942537, 17, 537300708120),
   (153426, true, 21556353, 2, 100043034273),
   (153430, true, 1320180266461225, 76982, 34777054584718223798475),
   (153439, true, 231361, 1, 83289960),
   (153454, true, 160178, 1, 18379152),
   (153502, false, 1150, 1, 5205360),
   (153510, true, 277440, 1, 121726800),
   (153546, true, 4171333, 1, 8513690653)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints773

#print axioms CongruentPoints773.on_curve
#print axioms CongruentPoints773.indep
#print axioms CongruentPoints773.count
