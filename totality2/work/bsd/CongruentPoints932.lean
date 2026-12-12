/-
  bsd/CongruentPoints932.lean — T39 goal G878: points for congruent curves in 185201–185400 with Tunnell A = 2B
  (n = 185210, 185262, 185290, 185334, 185339, 185374, 185385), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints932
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (185210, true, 320410, 1, 147997200),
   (185262, true, 535646650, 3, 12396968155880),
   (185290, false, 1302350, 13, 35704800600),
   (185334, false, 276, 17, 889830900),
   (185339, true, 2849308, 3, 3899277998),
   (185374, true, 121323760894, 87, 42256133121119680),
   (185385, true, 277440, 1, 108721800)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints932

#print axioms CongruentPoints932.on_curve
#print axioms CongruentPoints932.indep
#print axioms CongruentPoints932.count
