/-
  bsd/CongruentPoints1159.lean — T39 goal G901: points for congruent curves in 230601–230800 with Tunnell A = 2B
  (n = 230601, 230605, 230633, 230641, 230695, 230718, 230730, 230731, 230762, 230789, 230795), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1159
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (230601, true, 698992, 1, 551679436),
   (230605, false, 86436, 5, 1694756238),
   (230633, false, 153664, 5, 2259400584),
   (230641, false, 44979631, 53, 4334579727660),
   (230695, true, 37862545, 9, 202627596500),
   (230718, false, 1554486, 5, 6925335912),
   (230730, false, 72030, 1, 58829400),
   (230731, false, 1061291, 17, 68685650880),
   (230762, true, 320650, 1, 126067920),
   (230789, true, 655261898525, 619, 525570746277214560),
   (230795, true, 310005, 1, 115237200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints1159

#print axioms CongruentPoints1159.on_curve
#print axioms CongruentPoints1159.indep
#print axioms CongruentPoints1159.count
