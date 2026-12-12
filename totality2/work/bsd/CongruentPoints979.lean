/-
  bsd/CongruentPoints979.lean — T39 goal G883: points for congruent curves in 194601–194800 with Tunnell A = 2B
  (n = 194605, 194610, 194635, 194649, 194655, 194682, 194686, 194691, 194719, 194735, 194755, 194765), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints979
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (194605, true, 1469739753724225, 77562, 34065263314924750495225),
   (194610, true, 10417914, 5, 29733615288),
   (194635, true, 590940, 1, 428923950),
   (194649, true, 198927, 1, 18301284),
   (194655, false, 4655, 3, 119527100),
   (194682, true, 393132, 1, 214148340),
   (194686, true, 153172909534, 265, 59708481411941952),
   (194691, false, 171363, 1, 38253384),
   (194719, true, 18989115601, 89, 2608073175381360),
   (194735, true, 6106631178733969, 23845, 477123860686854168186828),
   (194755, false, 73205, 21, 23237929000),
   (194765, true, 1989265703404225, 71162, 77050383835102458181575)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints979

#print axioms CongruentPoints979.on_curve
#print axioms CongruentPoints979.indep
#print axioms CongruentPoints979.count
