/-
  bsd/CongruentPoints940.lean — T39 goal G879: points for congruent curves in 186801–187000 with Tunnell A = 2B
  (n = 186807, 186830, 186909, 186934, 186955, 186965, 186979, 186987, 186990), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints940
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (186807, false, 191844, 5, 2043810054),
   (186830, false, 87206906, 95, 15724890482328),
   (186909, true, 4907523, 1, 10863713448),
   (186934, false, 156816, 1, 40293000),
   (186955, true, 748225, 2, 21291975),
   (186965, true, 193375842885, 41, 85035986824253400),
   (186979, true, 566172412, 27, 13075468768934),
   (186987, true, 656548816729, 1540, 392295443055092317),
   (186990, false, 5026551360, 233, 625299146946000)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints940

#print axioms CongruentPoints940.on_curve
#print axioms CongruentPoints940.indep
#print axioms CongruentPoints940.count
