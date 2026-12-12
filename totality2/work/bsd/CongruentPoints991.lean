/-
  bsd/CongruentPoints991.lean — T39 goal G884: points for congruent curves in 197001–197200 with Tunnell A = 2B
  (n = 197006, 197015, 197026, 197030, 197085, 197087, 197094, 197099, 197119, 197169), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints991
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (197006, true, 11968594, 7, 24477779040),
   (197015, true, 470392637200369, 18258, 10102201020204385286753),
   (197026, false, 10598798, 27, 466330415824),
   (197030, true, 2657644, 3, 3227104628),
   (197085, false, 26813535, 32, 1035769655025),
   (197087, true, 44773025, 1, 299585264880),
   (197094, true, 30253929, 10, 126249645717),
   (197099, true, 197173, 1, 2398488),
   (197119, true, 15934257, 4, 62347547991),
   (197169, false, 32594303, 64, 4606970572351)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints991

#print axioms CongruentPoints991.on_curve
#print axioms CongruentPoints991.indep
#print axioms CongruentPoints991.count
