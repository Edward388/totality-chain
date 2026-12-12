/-
  bsd/CongruentPoints786.lean — T39 goal G855: points for congruent curves in 156001–156200 with Tunnell A = 2B
  (n = 156005, 156026, 156029, 156045, 156054, 156145, 156165, 156170), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints786
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (156005, true, 295245, 1, 136201500),
   (156026, true, 2441897, 2, 3689113611),
   (156029, true, 333770797441, 1364, 95165643372575295),
   (156045, true, 231931121611225, 9876, 3524531677901541437725),
   (156054, true, 65464653, 1, 529674507423),
   (156145, false, 11587455, 14, 96422646375),
   (156165, true, 33637941, 13, 120962035836),
   (156170, true, 196630, 1, 52978800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints786

#print axioms CongruentPoints786.on_curve
#print axioms CongruentPoints786.indep
#print axioms CongruentPoints786.count
