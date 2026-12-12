/-
  bsd/CongruentPoints816.lean — T39 goal G858: points for congruent curves in 162001–162200 with Tunnell A = 2B
  (n = 162042, 162053, 162077, 162085, 162097, 162110, 162133, 162134, 162158, 162174), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints816
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (162042, true, 229842, 1, 78146280),
   (162053, true, 9031665113316223225, 4852678, 24600749145388352146211059515),
   (162077, true, 56340411300625, 10612, 400085787901289679225),
   (162085, true, 299586699296329, 34170, 4019807179397509996483),
   (162097, true, 77968657, 12, 656885935225),
   (162110, false, 10094900, 9, 26680136300),
   (162133, true, 32097218108011225, 76038, 5747987198249841784721365),
   (162134, true, 956767756, 47, 27442682813700),
   (162158, true, 7097093137369, 5170, 14971445063480038653),
   (162174, true, 24350750448, 71, 3797726065441848)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints816

#print axioms CongruentPoints816.on_curve
#print axioms CongruentPoints816.indep
#print axioms CongruentPoints816.count
