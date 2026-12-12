/-
  bsd/CongruentPoints918.lean — T39 goal G877: points for congruent curves in 182401–182600 with Tunnell A = 2B
  (n = 182406, 182434, 182437, 182535, 182546, 182591), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints918
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (182406, true, 1084638192, 37, 34761717320616),
   (182434, false, 1533854, 15, 50801541056),
   (182437, true, 195726364774575625, 897222, 57240422563612428384301475),
   (182535, true, 4414938025, 93, 273953639980900),
   (182546, true, 82841850, 19, 456911462280),
   (182591, true, 451553702542849, 9342, 9589445906854678555175)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints918

#print axioms CongruentPoints918.on_curve
#print axioms CongruentPoints918.indep
#print axioms CongruentPoints918.count
