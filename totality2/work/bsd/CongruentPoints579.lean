/-
  bsd/CongruentPoints579.lean — T39 goal G786: points for congruent curves in 114601–114800 with Tunnell A = 2B
  (n = 114610, 114619, 114621, 114639, 114654, 114681, 114695, 114699, 114718, 114730, 114737, 114774), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints579
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (114610, true, 89968850, 23, 630501700800),
   (114619, true, 361669, 1, 206292240),
   (114621, true, 288261754062529, 26174, 4709099755427017324985),
   (114639, true, 114688, 1, 1135232),
   (114654, true, 232854, 1, 97798680),
   (114681, false, 52983, 2, 104882589),
   (114695, true, 15704350489, 129, 1953433258415288),
   (114699, true, 1590121, 2, 1919866195),
   (114718, true, 108149557321, 860, 22054732107484869),
   (114730, true, 46893429, 7, 318804517317),
   (114737, false, 155407, 8, 2894152905),
   (114774, true, 67324821, 23, 238693771125)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints579

#print axioms CongruentPoints579.on_curve
#print axioms CongruentPoints579.indep
#print axioms CongruentPoints579.count
