/-
  bsd/CongruentPoints767.lean — T39 goal G848: points for congruent curves in 152201–152400 with Tunnell A = 2B
  (n = 152205, 152214, 152222, 152234, 152295, 152302, 152306, 152313, 152327, 152355), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints767
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (152205, true, 184179, 1, 44507808),
   (152214, true, 1023414, 1, 1023810480),
   (152222, true, 133420756336, 65, 48733774755739416),
   (152234, false, 38452063, 16, 39339858831),
   (152295, true, 277255, 1, 121992200),
   (152302, true, 44124792303478441, 121690, 9256695116313497195359989),
   (152306, true, 4027122, 1, 8075721984),
   (152313, true, 90814773945880609, 766465, 4676471287759593542929148),
   (152327, true, 28952631985225, 8519, 143983930233685387560),
   (152355, false, 46389, 1, 31256316)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints767

#print axioms CongruentPoints767.on_curve
#print axioms CongruentPoints767.indep
#print axioms CongruentPoints767.count
