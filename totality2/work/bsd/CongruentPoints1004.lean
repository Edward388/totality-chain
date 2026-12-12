/-
  bsd/CongruentPoints1004.lean — T39 goal G885: points for congruent curves in 199601–199800 with Tunnell A = 2B
  (n = 199614, 199615, 199617, 199641, 199651, 199671, 199682, 199738, 199745, 199757, 199795), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1004
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (199614, true, 1875669037, 51, 78059220178049),
   (199615, true, 800865, 1, 694083000),
   (199617, false, 3124703, 4, 1168610255),
   (199641, false, 24032775, 11, 11973281580),
   (199651, true, 21481343231209, 1222, 99552075839693242605),
   (199671, true, 733295691601489, 59395, 5520066444099349150112),
   (199682, false, 69632, 1, 49384320),
   (199738, false, 11166183, 22, 320879453475),
   (199745, true, 721838680745, 1172, 567253891440074475),
   (199757, false, 1493284, 5, 5823364014),
   (199795, true, 11993404, 3, 41065473142)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 11 := rfl

end CongruentPoints1004

#print axioms CongruentPoints1004.on_curve
#print axioms CongruentPoints1004.indep
#print axioms CongruentPoints1004.count
