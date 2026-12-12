/-
  bsd/CongruentPoints215.lean — T39 goal G282: points for congruent curves in 41801–42000 with Tunnell A = 2B
  (n = 41801, 41810, 41815, 41830, 41847, 41853, 41865, 41881, 41906, 41910, 41934, 41937, 41943, 41979, 41990), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints215
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (41801, false, 2601, 1, 2127720),
   (41810, true, 115750985, 44, 890207753925),
   (41815, true, 554367025, 111, 4818912298100),
   (41830, false, 132661620, 607, 177509583860700),
   (41847, true, 1151329, 5, 515795392),
   (41853, false, 526683, 31, 29186861220),
   (41865, false, 1287735, 17, 13651749000),
   (41881, true, 260743, 1, 131414472),
   (41906, false, 553161022, 451, 200050027041312),
   (41910, false, 1259390, 7, 1820348200),
   (41934, true, 495198606, 79, 9355009093920),
   (41937, true, 37758186063361, 26845, 139081960395551350484),
   (41943, true, 42025, 1, 537920),
   (41979, false, 1310763, 217, 2263151085336),
   (41990, false, 12849434, 81, 986472579664)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 15 := rfl

end CongruentPoints215

#print axioms CongruentPoints215.on_curve
#print axioms CongruentPoints215.indep
#print axioms CongruentPoints215.count
