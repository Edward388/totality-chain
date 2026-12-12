/-
  bsd/CongruentPoints934.lean — T39 goal G878: points for congruent curves in 185601–185800 with Tunnell A = 2B
  (n = 185606, 185609, 185619, 185621, 185629, 185665, 185674, 185689, 185690, 185691, 185703, 185717, 185749, 185757), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints934
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (185606, true, 535806, 1, 367920120),
   (185609, true, 117787609, 7, 1274532473880),
   (185619, false, 13125, 1, 21212100),
   (185621, true, 1758971012007582025, 1299242, 2295545045975661834877848765),
   (185629, true, 7129157, 1, 19028738484),
   (185665, true, 175454064, 23, 1925792400588),
   (185674, true, 756857, 2, 126775341),
   (185689, true, 47775168, 13, 248990943768),
   (185690, false, 19220310, 11, 51016414800),
   (185691, true, 59786875, 1, 462281683400),
   (185703, true, 399847, 1, 223914320),
   (185717, true, 541212998080225, 25916, 12251812463974520668335),
   (185749, true, 1873116591753289, 65730, 73250294082189745716413),
   (185757, false, 35607143, 18, 289539947125)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints934

#print axioms CongruentPoints934.on_curve
#print axioms CongruentPoints934.indep
#print axioms CongruentPoints934.count
