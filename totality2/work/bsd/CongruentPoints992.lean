/-
  bsd/CongruentPoints992.lean — T39 goal G884: points for congruent curves in 197201–197400 with Tunnell A = 2B
  (n = 197201, 197210, 197258, 197286, 197319, 197321, 197354), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints992
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (197201, false, 187792, 1, 26081748),
   (197210, false, 160000, 1, 46116000),
   (197258, true, 7631901, 5, 16091156601),
   (197286, false, 193442, 1, 17045288),
   (197319, true, 913861433521, 2070, 331548565465336319),
   (197321, true, 1794793225, 91, 31455179265180),
   (197354, true, 2504283082, 71, 115007967958464)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints992

#print axioms CongruentPoints992.on_curve
#print axioms CongruentPoints992.indep
#print axioms CongruentPoints992.count
